/-
`xmss_pk_from_sig::<32>`'s outer loop: chain `c` from the signature chunk and its digit to its end,
absorbed into the public-key sponge (`0x2315c0` back to itself, or out to `0x2318cc`).
-/
import Harness.Shake.Xpk32Body
import Harness.Shake.WDigBase
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32 Harness.Shake.WDig
open Harness.Shake.Xmss16 (atom_weaken sepWP_mem28 cells_at at_mem)
open Harness.Shake.Wots32 (chainH chainH_length sepWP_mem32 f512)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

/-- Chain `c`'s signature block. -/
abbrev chunk (sig : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  ProofLib.ByteSlice.slice sig (32 * c) 32

/-- Chain `c`'s end: `15 - d` hashes from index `d`, the chain's digit. -/
abbrev vP (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (c : Nat) : List (BitVec 8) :=
  chainH seed layer tree 0#32 kp (BitVec.ofNat 32 c) ds[c]! (15 - ds[c]!) (chunk sig c)

/-- The public-key sponge after `c` chains. -/
abbrev pkP (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (c : Nat) : Sponge.Lanes × Nat :=
  Sponge.absorbL (result seed layer tree 1#32 kp 0#32 0#32)
    ((List.range c).flatMap (vP seed layer tree kp sig ds))

theorem pkP_succ (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (c : Nat) :
    Sponge.absorbL ((pkP seed layer tree kp sig ds c).1, (pkP seed layer tree kp sig ds c).2)
      (vP seed layer tree kp sig ds c) = pkP seed layer tree kp sig ds (c + 1) := by
  simp only [pkP, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Sponge.absorbL_append]

theorem pkP_ok (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (c : Nat) :
    (pkP seed layer tree kp sig ds c).1.length = 25 ∧ (pkP seed layer tree kp sig ds c).2 < 136 :=
  ⟨Sponge.absorbL_length _ _ (result_length _ _ _ _ _ _ _),
   Sponge.absorbL_pos _ _ (Sponge.absorbL_pos _ _ (by decide))⟩

/-- The outer loop's memory at chain `c`. -/
abbrev InvP (sp seedp sigp dp siglen : BitVec 64) (seed sig : List (BitVec 8)) (ds : List Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lim c : Nat) (F : SepProp) : SepProp :=
  ((sp + 96#64) ↦₆₄* (pkP seed layer tree kp sig ds c).1) ∗
  ((sp + 296#64) ↦₆₄ BitVec.ofNat 64 (pkP seed layer tree kp sig ds c).2) ∗
  memRegion (sp + 304#64) 32 ∗ memRegion (sp + 336#64) 28 ∗ memRegion (sp + 368#64) 208 ∗
  memRegion (sp + 576#64) 208 ∗ memRegion (sp + 784#64) 32 ∗ ((sp + 64#64) ↦₆₄ tree) ∗
  ((sp + 24#64) ↦₆₄ siglen) ∗ ((sp + 32#64) ↦₆₄ 67#64) ∗ ((sp + 40#64) ↦₆₄ dp) ∗
  ((sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((sp + 56#64) ↦₆₄ sigp) ∗
  (seedp ↦ₛ seed) ∗ (dp ↦ₛ WDig.enc ds) ∗ (sigp ↦ₛ sig) ∗ Tables ∗ rc ∗
  stackFrameAt sp 512 ∗ F

/-- The outer loop's registers. -/
structure RegsP (s : State) (seedp : BitVec 64) (layer kp : BitVec 32) : Prop where
  r19 : s.readReg64 (.gpr 19#5) = s.sp + 784#64
  r21 : s.readReg64 (.gpr 21#5) = seedp
  r22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp
  r25 : s.readReg64 (.gpr 25#5) = s.sp + 368#64
  r26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer
  r27 : s.readReg64 (.gpr 27#5) = s.sp + 304#64
  r28 : s.readReg64 (.gpr 28#5) = s.sp + 96#64
  r29 : s.readReg64 (.gpr 29#5) = s.sp + 576#64

theorem RegsP.of_keep {s s' : State} {seedp : BitVec 64} {layer kp : BitVec 32}
    (h : RegsP s seedp layer kp) (hsp : s'.sp = s.sp)
    (hk : ∀ r ∈ [19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5],
      s'.readReg64 (.gpr r) = s.readReg64 (.gpr r))
    (h29 : s'.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5)) : RegsP s' seedp layer kp where
  r19 := by rw [hk _ (by decide), h.r19, hsp]
  r21 := by rw [hk _ (by decide), h.r21]
  r22 := by rw [hk _ (by decide), h.r22]
  r25 := by rw [hk _ (by decide), h.r25, hsp]
  r26 := by rw [hk _ (by decide), h.r26]
  r27 := by rw [hk _ (by decide), h.r27, hsp]
  r28 := by rw [hk _ (by decide), h.r28, hsp]
  r29 := by rw [h29, h.r29, hsp]

theorem vP_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (c : Nat) (h : 32 * c + 32 ≤ sig.length) :
    (vP seed layer tree kp sig ds c).length = 32 :=
  chainH_length _ _ _ _ _ _ _ _ _ (ProofLib.ByteSlice.slice_length sig _ 32 h)

theorem sub_KO : ∀ r ∈ [19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5], r ∈ KO := by decide
theorem sub_KD : ∀ r ∈ [19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5], r ∈ KD := by decide
theorem sub_KS : ∀ r ∈ [19#5, 21#5, 22#5, 25#5, 26#5, 27#5, 28#5], r ∈ KS := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- From the copy at `0x231714`: chain `c`'s end absorbed, the counter stepped. -/
theorem otail (s : State) (seedp sigp dp siglen : BitVec 64) (seed sig : List (BitVec 8))
    (ds : List Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lim c : Nat)
    (hc : c < 67) (hsig : 32 * c + 32 ≤ sig.length)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231714#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsP s seedp layer kp) (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = 67 then 0x2318cc#64 else 0x2315c0#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp → RegsP s' seedp layer kp →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c + 1) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvP s.sp seedp sigp dp siglen seed sig ds layer tree kp lim (c + 1) F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 96#64) ↦₆₄* (pkP seed layer tree kp sig ds c).1) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (pkP seed layer tree kp sig ds c).2) ∗
       ((s.sp + 304#64) ↦ₛ vP seed layer tree kp sig ds c) ∗ memRegion (s.sp + 336#64) 28 ∗
       memRegion (s.sp + 368#64) 208 ∗ memRegion (s.sp + 576#64) 208 ∗
       memRegion (s.sp + 784#64) 32 ∗ ((s.sp + 64#64) ↦₆₄ tree) ∗
       ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 32#64) ↦₆₄ 67#64) ∗ ((s.sp + 40#64) ↦₆₄ dp) ∗
       ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((s.sp + 56#64) ↦₆₄ sigp) ∗
       (seedp ↦ₛ seed) ∗ (dp ↦ₛ WDig.enc ds) ∗
       (sigp ↦ₛ sig) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  obtain ⟨hA, hk⟩ := pkP_ok seed layer tree kp sig ds c
  have hv := vP_length seed layer tree kp sig ds c hsig
  rw [f512]
  refine sepWP_of_pre_eq ?_ (ocopy s _ hv _ hA _ c hk hc
    (memRegion (s.sp + 336#64) 28 ∗ memRegion (s.sp + 368#64) 208 ∗ memRegion (s.sp + 784#64) 32 ∗
     ((s.sp + 64#64) ↦₆₄ tree) ∗ ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 40#64) ↦₆₄ dp) ∗
     ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗ ((s.sp + 56#64) ↦₆₄ sigp) ∗
     (seedp ↦ₛ seed) ∗ (dp ↦ₛ WDig.enc ds) ∗ (sigp ↦ₛ sig) ∗ Tables ∗
     stackFrameAt (s.sp - 176#64) 336 ∗ F)
    target post hpc hrun hal hR.r27 hR.r28 hR.r29 h24 ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' h24' h29' hk'
  rw [pkP_succ]
  wp_reframe [(s.sp + 304#64) ↦ₛ vP seed layer tree kp sig ds c]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hv) ?_
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp'
    (hR.of_keep hsp' (fun r hr => hk'.1 r (sub_KO r hr)) (by rw [h29', hR.r29])) h24' hk'.2.2)
  simp only [InvP, Tables, f512]
  ac_rfl

theorem list32 (l : List (BitVec 8)) (h : l.length = 32) :
    ∃ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8,
      l = [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] := by
  match l, h with
  | [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31], _ =>
    exact ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, rfl⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
/-- One pass of the outer loop, `0x2315c0` to `0x2315c0` (or out to `0x2318cc`). -/
theorem obody (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (s : State) (seedp sigp dp siglen : BitVec 64) (seed sig : List (BitVec 8)) (ds : List Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lim c : Nat)
    (hseed : seed.length = 32) (hc : c < 67) (hds : ds.length = 67)
    (hdig : ∀ (j : Nat) (hj : j < ds.length), ds[j] < 16) (hsig : 2144 ≤ sig.length)
    (hlim : c < lim) (hlim2 : lim < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2315c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsP s seedp layer kp) (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c)
    (hnext : ∀ s' : State, s'.pc = (if c + 1 = 67 then 0x2318cc#64 else 0x2315c0#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp → RegsP s' seedp layer kp →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c + 1) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvP s.sp seedp sigp dp siglen seed sig ds layer tree kp lim (c + 1) F) post) :
    SepWP Harness.Text.textProg target s
      (InvP s.sp seedp sigp dp siglen seed sig ds layer tree kp lim c F) post := by
  have hcl : c < ds.length := by omega
  have hd := hdig c hcl
  have hdc : ds[c]! = ds[c] := by simp [hcl]
  have hsl : 32 * c + 32 ≤ sig.length := by omega
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, hch⟩ :=
    list32 (chunk sig c) (ProofLib.ByteSlice.slice_length sig _ 32 hsl)
  have hcC : (BitVec.ofNat 64 c).truncate 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  unfold InvP
  rw [WDig.enc_focus dp ds c hcl, ← WDig.shl2 c (by omega),
    pointsToBytes_focus sigp sig (32 * c) 32 hsl, ← shl5 c (by omega)]
  rw [show ProofLib.ByteSlice.slice sig (32 * c) 32 = chunk sig c from rfl, hch]
  wp_reframe [memRegion (s.sp + 304#64) 32]
  refine sepWP_mem32 fun z0 z1 z2 z3 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine sepWP_of_pre_eq ?_ (sload s sigp dp z0 z1 z2 z3 c lim ds[c] d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 hlim hlim2 hd
    (((s.sp + 96#64) ↦₆₄* (pkP seed layer tree kp sig ds c).1) ∗
     ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (pkP seed layer tree kp sig ds c).2) ∗
     memRegion (s.sp + 336#64) 28 ∗ memRegion (s.sp + 368#64) 208 ∗
     memRegion (s.sp + 576#64) 208 ∗ memRegion (s.sp + 784#64) 32 ∗ ((s.sp + 64#64) ↦₆₄ tree) ∗
     ((s.sp + 24#64) ↦₆₄ siglen) ∗ ((s.sp + 32#64) ↦₆₄ 67#64) ∗
     (seedp ↦ₛ seed) ∗ (dp ↦ₛ WDig.enc (ds.take c)) ∗
     ((dp + BitVec.ofNat 64 (4 * (c + 1))) ↦ₛ WDig.enc (ds.drop (c + 1))) ∗
     (sigp ↦ₛ sig.take (32 * c)) ∗ ((sigp + BitVec.ofNat 64 (32 * c + 32)) ↦ₛ sig.drop (32 * c + 32)) ∗
     Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
    target post hpc hrun hal h24 ?_)
  · simp only [Tables]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h23 hk1
  have hR1 : RegsP s1 seedp layer kp :=
    hR.of_keep hsp1 (fun r hr => hk1.1 r (sub_KD r hr)) hk1.2.1
  have e24 : s1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c := by
    rw [hk1.1 24#5 (by decide), h24]
  have fin : ∀ s' : State, s'.pc = (if c + 1 = 67 then 0x2318cc#64 else 0x2315c0#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s1.sp → RegsP s' seedp layer kp →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c + 1) →
      calleeSavedVRegs s' = calleeSavedVRegs s1 →
      SepWP Harness.Text.textProg target s'
        (InvP s1.sp seedp sigp dp siglen seed sig ds layer tree kp lim (c + 1) F) post := by
    intro s' hpc' hrun' hal' hsp' hR' h24' hv'
    rw [hsp1]
    exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) hR' h24' (hv'.trans hk1.2.2)
  rw [← hsp1]
  by_cases h15 : 14 < ds[c]
  · simp only [h15, ite_true] at hpc1
    have hv : vP seed layer tree kp sig ds c = [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] := by
      rw [vP, hdc, show ds[c] = 15 by omega, ← hch]; rfl
    refine sepWP_of_pre_eq ?_ (otail s1 seedp sigp dp siglen seed sig ds layer tree kp lim c hc hsl F
      target post hpc1 hrun1 hal1 hR1 e24 fin)
    rw [hv, WDig.enc_focus dp ds c hcl, ← WDig.shl2 c (by omega),
      pointsToBytes_focus sigp sig (32 * c) 32 hsl, ← shl5 c (by omega),
      show ProofLib.ByteSlice.slice sig (32 * c) 32 = chunk sig c from rfl, hch]
    simp only [Tables]; ac_rfl
  · simp only [h15, ite_false] at hpc1
    wp_reframe [memRegion (s1.sp + 336#64) 28]
    refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
    rw [cells_at]
    refine sepWP_of_pre_eq ?_ (fchain hmc hs32 seed hseed seedp layer tree kp (BitVec.ofNat 32 c)
      (14 - ds[c]) s1 [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] ds[c]
      o1 o0 o2 o3 o4 o5
      (((s1.sp + 96#64) ↦₆₄* (pkP seed layer tree kp sig ds c).1) ∗
       ((s1.sp + 296#64) ↦₆₄ BitVec.ofNat 64 (pkP seed layer tree kp sig ds c).2) ∗
       ((s1.sp + 24#64) ↦₆₄ siglen) ∗ ((s1.sp + 32#64) ↦₆₄ 67#64) ∗
       ((s1.sp + 40#64) ↦₆₄ dp) ∗ ((s1.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
       ((s1.sp + 56#64) ↦₆₄ sigp) ∗
       ((dp + BitVec.ofNat 64 c <<< 2) ↦₃₂ BitVec.ofNat 32 ds[c]) ∗
       (dp ↦ₛ WDig.enc (ds.take c)) ∗
       ((dp + BitVec.ofNat 64 (4 * (c + 1))) ↦ₛ WDig.enc (ds.drop (c + 1))) ∗
       ((sigp + BitVec.ofNat 64 c <<< 5) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗
       (sigp ↦ₛ sig.take (32 * c)) ∗
       ((sigp + BitVec.ofNat 64 (32 * c + 32)) ↦ₛ sig.drop (32 * c + 32)) ∗ F)
      target post (by simp) (by omega) hpc1 hrun1 hal1 hR1.r19 hR1.r25 hR1.r27 hR1.r29 hR1.r21
      (by rw [hR1.r26]; apply BitVec.eq_of_toNat_eq; simp)
      (by rw [hR1.r22]; apply BitVec.eq_of_toNat_eq; simp) (by rw [e24, hcC]) h23 ?_)
    · simp only [Tables]; ac_rfl
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have hR2 : RegsP s2 seedp layer kp :=
      hR1.of_keep hsp2 (fun r hr => hk2.1 r (sub_KS r hr)) hk2.2.1
    have e24' : s2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c := by
      rw [hk2.1 24#5 (by decide), e24]
    have hv : chainH seed layer tree 0#32 kp (BitVec.ofNat 32 c) ds[c] (14 - ds[c] + 1)
        [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] = vP seed layer tree kp sig ds c := by
      rw [vP, hdc, ← hch, show 14 - ds[c] + 1 = 15 - ds[c] by omega]
    rw [hv]
    wp_reframe [At (s1.sp + 336#64) layer tree 0#32 kp (BitVec.ofNat 32 c) 14#32]
    refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
    rw [← hsp2]
    refine sepWP_of_pre_eq ?_ (otail s2 seedp sigp dp siglen seed sig ds layer tree kp lim c hc hsl F
      target post hpc2 hrun2 hal2 hR2 e24' ?_)
    · rw [WDig.enc_focus dp ds c hcl, ← WDig.shl2 c (by omega),
        pointsToBytes_focus sigp sig (32 * c) 32 hsl, ← shl5 c (by omega),
        show ProofLib.ByteSlice.slice sig (32 * c) 32 = chunk sig c from rfl, hch]
      simp only [Tables]; ac_rfl
    intro s' hpc' hrun' hal' hsp' hR' h24' hv'
    rw [hsp2]
    exact fin s' hpc' hrun' hal' (hsp'.trans hsp2) hR' h24' (hv'.trans hk2.2.2)

/-- The outer loop over chains `c … 66`. -/
theorem oloop (hmc : MemcpyOk) (hs32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (seedp sigp dp siglen : BitVec 64) (seed sig : List (BitVec 8)) (ds : List Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lim : Nat)
    (hseed : seed.length = 32) (hds : ds.length = 67)
    (hdig : ∀ (j : Nat) (hj : j < ds.length), ds[j] < 16) (hsig : 2144 ≤ sig.length)
    (hlim : 67 ≤ lim) (hlim2 : lim < 2 ^ 32) (n : Nat) :
    ∀ (s : State) (c : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    c + n + 1 = 67 → s.pc = 0x2315c0#64 → s.status = .Running → s.spAligned = true →
    RegsP s seedp layer kp → s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c →
    (∀ s' : State, s'.pc = 0x2318cc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsP s' seedp layer kp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvP s.sp seedp sigp dp siglen seed sig ds layer tree kp lim 67 F) post) →
    SepWP Harness.Text.textProg target s
      (InvP s.sp seedp sigp dp siglen seed sig ds layer tree kp lim c F) post := by
  induction n with
  | zero =>
    intro s c F target post hcn hpc hrun hal hR h24 hnext
    have hc : c = 66 := by omega
    subst hc
    refine obody hmc hs32 s seedp sigp dp siglen seed sig ds layer tree kp lim 66 hseed (by decide)
      hds hdig hsig (by omega) hlim2 F target post hpc hrun hal hR h24 ?_
    intro s' hpc' hrun' hal' hsp' hR' _ hv'
    exact hnext s' (by simpa using hpc') hrun' hal' hsp' hR' hv'
  | succ n ih =>
    intro s c F target post hcn hpc hrun hal hR h24 hnext
    refine obody hmc hs32 s seedp sigp dp siglen seed sig ds layer tree kp lim c hseed (by omega)
      hds hdig hsig (by omega) hlim2 F target post hpc hrun hal hR h24 ?_
    intro s' hpc' hrun' hal' hsp' hR' h24' hv'
    have hne : c + 1 ≠ 67 := by omega
    simp only [hne, ite_false] at hpc'
    have := ih s' (c + 1) F target post (by omega) hpc' hrun' hal' hR' h24'
      (fun s2 h1 h2 h3 h4 h5 h6 =>
        by rw [hsp']; exact hnext s2 h1 h2 h3 (h4.trans hsp') h5 (h6.trans hv'))
    rwa [hsp'] at this

end Harness.Shake.Xpk32
