/-
`xmss_pk_from_sig::<16>`'s climb setup (`0x22ca68`) and climb loop (`0x22cb5c`): one level of the
XMSS authentication path per pass, `thash_pair` over the node and the path block in the order the
index bit gives.
-/
import Harness.Shake.Xpk16Tail
import Harness.Shake.Climb16
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Xpk16

arm64_proof_prelude

theorem ult575 (n : Nat) (h1 : 575 < n) (h2 : n < 2 ^ 32) :
    (575#64).ult (BitVec.ofNat 64 n) = true := by
  unfold BitVec.ult; simp only [decide_eq_true_eq, BitVec.toNat_ofNat]; omega

theorem bnd_calc (siglen : Nat) (h1 : 575 < siglen) (h2 : siglen < 2 ^ 32) :
    (BitVec.ofNat 64 siglen - 560#64) >>> 4 = BitVec.ofNat 64 ((siglen - 560) / 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

set_option maxHeartbeats 16000000 in
/-- `0x22ca68` to `0x22cb5c`: initialise the climb loop registers (`x21=2, x27=0, x25=hp, x28=1,
x24=(siglen-560)/16, x23=sigp+560`). -/
theorem xinit (s : State) (sigp : BitVec 64) (siglen hp : Nat)
    (hsl575 : 575 < siglen) (hsl : siglen < 2 ^ 32) (hhp : hp < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ca68#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x22cb5c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 21#5) = 2#64 → s'.readReg64 (.gpr 27#5) = 0#64 →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 hp → s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 1 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((siglen - 560) / 16) →
      s'.readReg64 (.gpr 23#5) = sigp + 560#64 →
      KeepRegs [19#5, 20#5, 22#5, 26#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((s.sp + 56#64) ↦₆₄ sigp) ∗
         TreeTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((s.sp + 56#64) ↦₆₄ sigp) ∗
       TreeTyp ∗ F) post := by
  have hcode := xpk16_hasCode
  simp only [TreeTyp]
  wp_sym_steps 14
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [TreeTyp]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm, h10]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [wp_norm]
  · simp only [wp_norm, ult575 siglen hsl575 hsl, ite_true]
    exact bnd_calc siglen hsl575 hsl
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x22cb5c` to the `tbnz`: the path bounds check, `ti / 2`, the ADRS for this level. -/
theorem xhead (s : State) (layer : BitVec 32) (tree o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (j ti remB : Nat) (hremB0 : 0 < remB) (hremB : remB < 2 ^ 32) (hj : j + 1 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cb5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = tree)
    (h21 : s.readReg64 (.gpr 21#5) = 2#64)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 remB)
    (h26 : (s.readReg64 (.gpr 26#5)).truncate 32 = layer)
    (h27 : s.readReg64 (.gpr 27#5) = 0#64)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x22caa0#64 else 0x22cb88#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 416#64 → s1.readReg64 (.gpr 2#5) = s.sp + 624#64 →
      s1.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (At (s.sp + 624#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (Cells (s.sp + 624#64) o0 o1 o2 o3 o4 o5 ∗ F) post := by
  have hcode := xpk16_hasCode
  have hne : (BitVec.ofNat 64 remB == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 11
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

set_option maxHeartbeats 32000000 in
/-- `0x22cab0`, after `thash_pair`: the new node gathered into `sp + 384`, the pointers and
counters advanced, and the loop branch. -/
theorem xtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 16)
    (hnode : node.length = 16) (q : BitVec 64) (j ti rem remB : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32)
    (hremB0 : 0 < remB) (hremB : remB < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cab0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h23 : s.readReg64 (.gpr 23#5) = q)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 remB)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 rem)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22cba0#64 else 0x22cb5c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = q + 16#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (remB - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [19#5, 20#5, 21#5, 26#5, 27#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 416#64) ↦ₛ out) ∗ ((s.sp + 384#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 416#64) ↦ₛ out) ∗ ((s.sp + 384#64) ↦ₛ node) ∗ F) post := by
  have hcode := xpk16_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩ := Climb16.len16 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, rfl⟩ := Climb16.len16 node hnode
  rw [Climb16.split16 (s.sp + 384#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    show s.sp + 384#64 + 8#64 = s.sp + 392#64 from by bv_omega, Thash16.bytes16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 43
  rw [sub1_eq0 rem hrem0 hrem]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [← pair_bytes (s.sp + 384#64), Thash16.bytes16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  · by_cases h : rem = 1 <;> simp [wp_norm, h]
  · simp [wp_norm, h23]
  · simp only [wp_norm, h24]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [wp_norm, h25]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [wp_norm, h28]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [wp_norm, h29]; apply BitVec.eq_of_toNat_eq; simp; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x22caa0` (odd index): `thash_pair` over the path block then the node, then the gather. -/
theorem xodd (hpair : subroutine_ok Harness.Text.textProg 0x22cbe0#64 ThashPair16.thashPair16Spec)
    (s : State) (seedp q : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (hauth : auth.length = 16)
    (layer w2 w3 : BitVec 32) (tree : BitVec 64) (j ti rem remB : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32)
    (hremB0 : 0 < remB) (hremB : remB < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22caa0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 416#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 624#64)
    (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (h23 : s.readReg64 (.gpr 23#5) = q)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 remB)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 rem)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22cba0#64 else 0x22cb5c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = q + 16#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (remB - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [19#5, 20#5, 21#5, 26#5, 27#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 416#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 16) ∗
         ((s.sp + 384#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 16) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 624#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 416#64) 16 ∗ (seedp ↦ₛ seed) ∗ At (s.sp + 624#64) layer tree 2#32 0#32 w2 w3 ∗
       ((s.sp + 384#64) ↦ₛ node) ∗ (q ↦ₛ auth) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := xpk16_hasCode
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_pair16 hpair _ (s.sp + 416#64) seedp (s.sp + 624#64) q (s.sp + 384#64)
    seed hseed layer tree 2#32 0#32 w2 w3 auth node hauth hnode s.sp F 0x22cab0#64 target post
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, h20]) (by simp [wp_norm, hx2])
    (by simp [wp_norm, h23]) (by simp [wp_norm]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hout : (Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 16).length = 16 := by
    simp [Spec.shake256_length]
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (xtail sf _ node hout hnode q j ti rem remB hj hrem0 hrem hremB0 hremB hti
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 624#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
      Thash16.Tables2 ∗ rc ∗ stackFrameAt sf.sp 1008 ∗ F)
    target post hpcf hrunf half (by rw [c23, h23]) (by rw [c24, h24]) (by rw [c25, h25])
    (by rw [c28, h28]) (by rw [cfp, h29]) ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' e23 e24 e25 e28 e22 hk'
  rw [hspf] at *
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) e23 e24 e25 e28 e22 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
      simp [wp_norm, c19, c20, c21, c26, c27]
  · rw [hk'.2.2]; simp [wp_norm, cv]

set_option maxHeartbeats 32000000 in
/-- `0x22cb88` (even index): `thash_pair` over the node then the path block, then the gather. -/
theorem xeven (hpair : subroutine_ok Harness.Text.textProg 0x22cbe0#64 ThashPair16.thashPair16Spec)
    (s : State) (seedp q : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (hauth : auth.length = 16)
    (layer w2 w3 : BitVec 32) (tree : BitVec 64) (j ti rem remB : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32)
    (hremB0 : 0 < remB) (hremB : remB < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cb88#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 416#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 624#64)
    (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (h23 : s.readReg64 (.gpr 23#5) = q)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 remB)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 rem)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22cba0#64 else 0x22cb5c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = q + 16#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (remB - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [19#5, 20#5, 21#5, 26#5, 27#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 416#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 16) ∗
         ((s.sp + 384#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 16) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 624#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 416#64) 16 ∗ (seedp ↦ₛ seed) ∗ At (s.sp + 624#64) layer tree 2#32 0#32 w2 w3 ∗
       ((s.sp + 384#64) ↦ₛ node) ∗ (q ↦ₛ auth) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := xpk16_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (call_pair16 hpair _ (s.sp + 416#64) seedp (s.sp + 624#64) (s.sp + 384#64) q
    seed hseed layer tree 2#32 0#32 w2 w3 node auth hnode hauth s.sp F 0x22cab0#64 target post
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, h20]) (by simp [wp_norm, hx2])
    (by simp [wp_norm]) (by simp [wp_norm, h23]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hout : (Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 16).length = 16 := by
    simp [Spec.shake256_length]
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (xtail sf _ node hout hnode q j ti rem remB hj hrem0 hrem hremB0 hremB hti
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 624#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
      Thash16.Tables2 ∗ rc ∗ stackFrameAt sf.sp 1008 ∗ F)
    target post hpcf hrunf half (by rw [c23, h23]) (by rw [c24, h24]) (by rw [c25, h25])
    (by rw [c28, h28]) (by rw [cfp, h29]) ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' e23 e24 e25 e28 e22 hk'
  rw [hspf] at *
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) e23 e24 e25 e28 e22 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp)] <;>
      simp [wp_norm, c19, c20, c21, c26, c27]
  · rw [hk'.2.2]; simp [wp_norm, cv]

/-- The climb loop's memory with node `node`. -/
abbrev InvX (sp seedp sigp : BitVec 64) (seed sig : List (BitVec 8))
    (node : List (BitVec 8)) (F : SepProp) : SepProp :=
  memRegion (sp + 624#64) 28 ∗ memRegion (sp + 416#64) 16 ∗
  ((sp + 384#64) ↦ₛ node) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
  stackFrameAt sp 1008 ∗ F

/-- The climb loop's fixed registers. -/
structure RegsX (s : State) (seedp tree : BitVec 64) (layer : BitVec 32) : Prop where
  r19 : s.readReg64 (.gpr 19#5) = tree
  r20 : s.readReg64 (.gpr 20#5) = seedp
  r21 : s.readReg64 (.gpr 21#5) = 2#64
  r26 : (s.readReg64 (.gpr 26#5)).truncate 32 = layer
  r27 : s.readReg64 (.gpr 27#5) = 0#64

theorem RegsX.of_keep {s s' : State} {seedp tree : BitVec 64} {layer : BitVec 32}
    (h : RegsX s seedp tree layer)
    (hk : ∀ r ∈ [19#5, 20#5, 21#5, 26#5, 27#5],
      s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) : RegsX s' seedp tree layer where
  r19 := by rw [hk _ (by decide), h.r19]
  r20 := by rw [hk _ (by decide), h.r20]
  r21 := by rw [hk _ (by decide), h.r21]
  r26 := by rw [hk _ (by decide), h.r26]
  r27 := by rw [hk _ (by decide), h.r27]

theorem qstep (sigp : BitVec 64) (j : Nat) (h : 560 + 16 * (j + 1) < 2 ^ 64) :
    sigp + BitVec.ofNat 64 (560 + 16 * j) + 16#64 = sigp + BitVec.ofNat 64 (560 + 16 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One climb level at height `j`, `0x22cb5c` back to itself (or out to `0x22cba0`). -/
theorem xstep (hpair : subroutine_ok Harness.Text.textProg 0x22cbe0#64 ThashPair16.thashPair16Spec)
    (s : State) (seedp sigp : BitVec 64) (seed sig node : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (layer : BitVec 32) (tree : BitVec 64)
    (j ti rem remB : Nat) (hrem0 : 0 < rem) (hremB : rem ≤ remB) (hremB2 : remB < 2 ^ 32)
    (hsig : 560 + 16 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cb5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsX s seedp tree layer)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (h23 : s.readReg64 (.gpr 23#5) = sigp + BitVec.ofNat 64 (560 + 16 * j))
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 remB)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 rem)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22cba0#64 else 0x22cb5c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp → RegsX s' seedp tree layer →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 23#5) = sigp + BitVec.ofNat 64 (560 + 16 * (j + 1)) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (remB - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig
          (Climb16.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16))
          F) post) :
    SepWP Harness.Text.textProg target s (InvX s.sp seedp sigp seed sig node F) post := by
  have hoff : 560 + 16 * j + 16 ≤ sig.length := by omega
  have hauth : (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16).length = 16 :=
    ProofLib.ByteSlice.slice_length sig _ 16 hoff
  unfold InvX
  rw [pointsToBytes_focus sigp sig (560 + 16 * j) 16 hoff]
  wp_reframe [memRegion (s.sp + 624#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  refine sepWP_of_pre_eq ?_ (xhead s layer tree o0 o1 o2 o3 o4 o5 j ti remB (by omega) hremB2 (by omega) hti
    (memRegion (s.sp + 416#64) 16 ∗ ((s.sp + 384#64) ↦ₛ node) ∗
     ((sigp + BitVec.ofNat 64 (560 + 16 * j)) ↦ₛ ProofLib.ByteSlice.slice sig (560 + 16 * j) 16) ∗
     (sigp ↦ₛ sig.take (560 + 16 * j)) ∗
     ((sigp + BitVec.ofNat 64 (560 + 16 * j + 16)) ↦ₛ sig.drop (560 + 16 * j + 16)) ∗
     (seedp ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F)
    target post hpc hrun hal hR.r19 hR.r21 h22 h24 hR.r26 hR.r27 h28 ?_)
  · simp only [Tables, Thash16.Tables2]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hx0 hx2 hx29 hk1
  have k20 := hk1.1 20#5 (by decide)
  have k23 := hk1.1 23#5 (by decide)
  have k24 := hk1.1 24#5 (by decide)
  have k25 := hk1.1 25#5 (by decide)
  have k28 := hk1.1 28#5 (by decide)
  have hR1 : RegsX s1 seedp tree layer := hR.of_keep fun r hr => hk1.1 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h <;> simp [h])
  rw [← hsp1]
  have fin : ∀ (va vb : List (BitVec 8)), (va ++ vb) =
      (if ti % 2 = 1 then ProofLib.ByteSlice.slice sig (560 + 16 * j) 16 ++ node
       else node ++ ProofLib.ByteSlice.slice sig (560 + 16 * j) 16) →
      ∀ s' : State, s'.pc = (if rem = 1 then 0x22cba0#64 else 0x22cb5c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s1.sp →
      s'.readReg64 (.gpr 23#5) = sigp + BitVec.ofNat 64 (560 + 16 * j) + 16#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (remB - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [19#5, 20#5, 21#5, 26#5, 27#5] s1 s' →
      SepWP Harness.Text.textProg target s'
        (((s1.sp + 416#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32
            (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 16) ∗
         ((s1.sp + 384#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32
            (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 16) ∗
         (seedp ↦ₛ seed) ∗
         At (s1.sp + 624#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((sigp + BitVec.ofNat 64 (560 + 16 * j)) ↦ₛ ProofLib.ByteSlice.slice sig (560 + 16 * j) 16) ∗
         Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s1.sp 1008 ∗
         ((sigp ↦ₛ sig.take (560 + 16 * j)) ∗
          ((sigp + BitVec.ofNat 64 (560 + 16 * j + 16)) ↦ₛ sig.drop (560 + 16 * j + 16)) ∗ F)) post := by
    intro va vb hvv s' hpc' hrun' hal' hsp' e23 e24 e25 e28 e22 hk'
    have hup : Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1))
        (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 16 =
        Climb16.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16) := by
      rw [Climb16.up, List.append_assoc _ va vb, hvv]
    have hul := Climb16.up_length seed layer tree 2#32 0#32 j ti node
      (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16)
    rw [hup]
    wp_reframe [(s1.sp + 416#64) ↦ₛ Climb16.up seed layer tree 2#32 0#32 j ti node
      (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16)]
    refine atom_weaken (pointsToBytes_entails_memRegion_of_length hul) ?_
    wp_reframe [At (s1.sp + 624#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))]
    refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
      (hR1.of_keep fun r hr => hk'.1 r hr) e22 (by rw [e23, qstep sigp j (by omega)])
      e24 e25 e28 (hk'.2.2.trans hk1.2.2))
    unfold InvX
    rw [hsp1, pointsToBytes_focus sigp sig (560 + 16 * j) 16 hoff]
    simp only [Tables, Thash16.Tables2]; ac_rfl
  by_cases hodd : ti % 2 = 1
  · simp only [hodd, ite_true] at hpc1
    refine sepWP_of_pre_eq ?_ (xodd hpair s1 seedp (sigp + BitVec.ofNat 64 (560 + 16 * j)) seed node
      (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16) hseed hnode hauth layer
      (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j ti rem remB (by omega) hrem0 (by omega)
      (by omega) hremB2 hti
      ((sigp ↦ₛ sig.take (560 + 16 * j)) ∗
       ((sigp + BitVec.ofNat 64 (560 + 16 * j + 16)) ↦ₛ sig.drop (560 + 16 * j + 16)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [hx0, hsp1]) (by rw [hx2, hsp1]) (by rw [k20, hR.r20])
      (by rw [k23, h23]) (by rw [k24, h24]) (by rw [k25, h25]) (by rw [k28, h28]) hx29
      (fin _ _ (by simp [hodd])))
    rw [hsp1]; ac_rfl
  · simp only [hodd, ite_false] at hpc1
    refine sepWP_of_pre_eq ?_ (xeven hpair s1 seedp (sigp + BitVec.ofNat 64 (560 + 16 * j)) seed node
      (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16) hseed hnode hauth layer
      (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j ti rem remB (by omega) hrem0 (by omega)
      (by omega) hremB2 hti
      ((sigp ↦ₛ sig.take (560 + 16 * j)) ∗
       ((sigp + BitVec.ofNat 64 (560 + 16 * j + 16)) ↦ₛ sig.drop (560 + 16 * j + 16)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [hx0, hsp1]) (by rw [hx2, hsp1]) (by rw [k20, hR.r20])
      (by rw [k23, h23]) (by rw [k24, h24]) (by rw [k25, h25]) (by rw [k28, h28]) hx29
      (fin _ _ (by simp [hodd])))
    rw [hsp1]; ac_rfl

/-- The climb loop over `n + 1` levels starting at height `j`. -/
theorem xloop (hpair : subroutine_ok Harness.Text.textProg 0x22cbe0#64 ThashPair16.thashPair16Spec)
    (seedp sigp : BitVec 64) (seed sig : List (BitVec 8)) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (hsl : sig.length < 2 ^ 32) (n : Nat) :
    ∀ (s : State) (j remB : Nat) (node : List (BitVec 8)) (ti : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    n + 1 ≤ remB → remB < 2 ^ 32 → 560 + 16 * (j + (n + 1)) ≤ sig.length →
    node.length = 16 → ti < 2 ^ 32 →
    s.pc = 0x22cb5c#64 → s.status = .Running → s.spAligned = true →
    RegsX s seedp tree layer →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti →
    s.readReg64 (.gpr 23#5) = sigp + BitVec.ofNat 64 (560 + 16 * j) →
    s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 remB →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (n + 1) →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1) →
    (∀ s' : State, s'.pc = 0x22cba0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsX s' seedp tree layer → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig
          (Climb16.climbR seed layer tree 2#32 0#32 sig 560 j (n + 1) node ti).1 F) post) →
    SepWP Harness.Text.textProg target s (InvX s.sp seedp sigp seed sig node F) post := by
  induction n with
  | zero =>
    intro s j remB node ti F target post hremB hremB2 hsig hnode hti hpc hrun hal hR h22 h23 h24 h25 h28 hnext
    refine xstep hpair s seedp sigp seed sig node hseed hnode layer tree j ti 1 remB (by omega)
      hremB hremB2 hsig hsl hti F target post hpc hrun hal hR h22 h23 h24 h25 h28 ?_
    intro s' hpc' hrun' hal' hsp' hR' _ _ _ _ _ hv'
    simp only [ite_true] at hpc'
    have hc : (Climb16.climbR seed layer tree 2#32 0#32 sig 560 j 1 node ti).1 =
        Climb16.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16) := by
      simp [Climb16.climbR, Climb16.climbF]
    rw [← hc]
    exact hnext s' hpc' hrun' hal' hsp' hR' hv'
  | succ n ih =>
    intro s j remB node ti F target post hremB hremB2 hsig hnode hti hpc hrun hal hR h22 h23 h24 h25 h28 hnext
    refine xstep hpair s seedp sigp seed sig node hseed hnode layer tree j ti (n + 2) remB (by omega)
      hremB hremB2 hsig hsl hti F target post hpc hrun hal hR h22 h23 h24 h25 h28 ?_
    intro s' hpc' hrun' hal' hsp' hR' e22 e23 e24 e25 e28 hv'
    have hne : ¬ (n + 2 = 1) := by omega
    simp only [hne, ite_false] at hpc'
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub] at e25
    have hdiv : ti / 2 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hti
    have := ih s' (j + 1) (remB - 1)
      (Climb16.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (560 + 16 * j) 16))
      (ti / 2) F target post (by omega) (by omega) (by omega)
      (Climb16.up_length _ _ _ _ _ _ _ _ _) hdiv hpc' hrun' hal' hR' e22 e23 e24 e25 e28
      (fun s2 h1 h2 h3 h4 h5 h6 => by
        rw [hsp']
        have hcr := Climb16.climbR_succ seed layer tree 2#32 0#32 sig 560 j (n + 1) node ti
        rw [← hcr]
        exact hnext s2 h1 h2 h3 (h4.trans hsp') h5 (h6.trans hv'))
    rwa [hsp'] at this

end Harness.Shake.Xpk16
