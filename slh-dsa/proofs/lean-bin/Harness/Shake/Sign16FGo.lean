/-
\`slh_sign_internal_with::<Shake, 16>\`: the FORS signature as a whole (\`0x22ac70\` to \`0x22a4bc\`):
the empty signature \`Vec\`, the address fields copied to the stack, the loop over the \`k\` trees,
and the registers reloaded for the \`fors_pk_from_sig\` call.
-/
import Harness.Shake.Sign16FLoop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Alloc
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- What the FORS setup leaves alone. -/
abbrev KG : List (BitVec 5) := [21#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- \`0x22ac70\`: the signature \`Vec\` emptied, the tree address and key-pair index saved, and
(with \`a ≠ 0\`) the digit pointer kept at \`sp + 0x40\` before the tree loop. -/
theorem forsEnt (s : State) (dp tree u0 u1 u2 u3 u4 u6 r : BitVec 64)
    (layer typ kq w2 w3 u5 : BitVec 32) (n : Nat) (hn : n + 1 < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ac70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = r)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hnext : ∀ s' : State, s'.pc = 0x22ad60#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = dp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ([] : List (BitVec 8)).length →
      (s'.readReg64 (.gpr 23#5)).truncate 32 = layer →
      s'.readReg64 (.gpr 24#5) = 1#64 →
      KeepRegsV KG s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 664#64) ↦₆₄ dp) ∗ Harness.Shake.Xmss16.Cells (s.sp + 448#64) tree layer typ kq w2 w3 ∗
         ((s.sp + 416#64) ↦₆₄ 0#64) ∗ ((s.sp + 424#64) ↦₆₄ 1#64) ∗ ((s.sp + 432#64) ↦₆₄ 0#64) ∗
         ((s.sp + 40#64) ↦₆₄ r) ∗ ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kq) ∗
         ((s.sp + 64#64) ↦₆₄ dp) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 664#64) ↦₆₄ dp) ∗ Harness.Shake.Xmss16.Cells (s.sp + 448#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 416#64) ↦₆₄ u0) ∗ ((s.sp + 424#64) ↦₆₄ u1) ∗ ((s.sp + 432#64) ↦₆₄ u2) ∗
       ((s.sp + 40#64) ↦₆₄ u3) ∗ ((s.sp + 168#64) ↦₆₄ u4) ∗ ((s.sp + 160#64) ↦₃₂ u5) ∗
       ((s.sp + 64#64) ↦₆₄ u6) ∗ F) post := by
  have hcode := sign16_hasCode
  simp only [Harness.Shake.Xmss16.Cells]
  wp_sym_steps 14
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n + 1))) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  simp only [hz, Bool.false_eq_true, not_false_eq_true, ite_true]
  wp_sym_steps 2
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  · refine ⟨fun q hq => ?_, trivial, ?_⟩
    · simp only [KG, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- What the FORS exit leaves alone. -/
abbrev KX : List (BitVec 5) := [19#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 4000000 in
/-- `0x22ae90`: the two registers the FORS loop used reloaded, then on to the
`fors_pk_from_sig` call. -/
theorem forsExit (s : State) (w20 w21 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ae90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22a4bc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = w20 → s'.readReg64 (.gpr 21#5) = w21 →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 48#64) ↦₆₄ w20) ∗ ((s.sp + 32#64) ↦₆₄ w21) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 48#64) ↦₆₄ w20) ∗ ((s.sp + 32#64) ↦₆₄ w21) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 3
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun q hq => ?_, trivial, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

/-- The digit `Vec`'s three cells and the next four bytes, the address scratch of the loop. -/
theorem cells28 (sp x y z : BitVec 64) :
    (((sp + 656#64) ↦₆₄ x) ∗ ((sp + 664#64) ↦₆₄ y) ∗ ((sp + 672#64) ↦₆₄ z) ∗
      memRegion (sp + 680#64) 4) ⊢ memRegion (sp + 656#64) 28 := by
  rw [memRegion_split' (b := sp + 656#64) (n := 8) (k := 20) (b' := sp + 664#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega),
    memRegion_split' (b := sp + 664#64) (n := 8) (k := 12) (b' := sp + 672#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega),
    memRegion_split' (b := sp + 672#64) (n := 8) (k := 4) (b' := sp + 680#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega)]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono
    (pointsTo64_entails_memRegion _ _) (sepConj_mono_left (pointsTo64_entails_memRegion _ _)))

theorem goP (d C z0 z1 z2 r t k dd m4 c l v w20 w21 H M sd sk e T T2 rc sf F : SepProp) :
    (d ∗ C ∗ z0 ∗ z1 ∗ z2 ∗ r ∗ t ∗ k ∗ dd ∗
      (m4 ∗ c ∗ l ∗ v ∗ w20 ∗ w21 ∗ H ∗ M ∗ sd ∗ sk ∗ e ∗ T ∗ T2 ∗ rc ∗ sf ∗ F)) =
    ((c ∗ d ∗ l ∗ m4) ∗ (z0 ∗ z1 ∗ H) ∗ z2 ∗ M ∗ sd ∗ sk ∗ t ∗ k ∗ e ∗ T ∗ T2 ∗ rc ∗ sf ∗ C ∗
      dd ∗ v ∗ (r ∗ w20 ∗ w21 ∗ F)) := by
  ac_rfl

theorem goQ (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 r w20 w21 F : SepProp) :
    (x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ x10 ∗ x11 ∗ x12 ∗ x13 ∗ x14 ∗ x15 ∗ x16 ∗
      (r ∗ w20 ∗ w21 ∗ F)) =
    (w20 ∗ w21 ∗ (x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ x10 ∗ x11 ∗ x12 ∗ x13 ∗ x14 ∗ x15 ∗
      x16 ∗ r ∗ F)) := by
  ac_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x22ac70` to `0x22a4bc` (with `a = n + 1 ≠ 0` and `k = m + 1` trees): the whole FORS
signature `forsSigF … 0 k` in a fresh `Vec` at `sp + 0x1a0`. -/
theorem forsGo (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22b754#64 (Fors16.fors16Spec z))
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (s : State) (dp tree u0 u1 u2 u3 u4 u6 r c0 l0 v29 w20 w21 : BitVec 64)
    (layer typ kq w2 w3 u5 : BitVec 32) (ds : List Nat) (n m off0 : Nat)
    (hn : n + 1 < 32) (hdl : ds.length < 2 ^ 32)
    (hds : ∀ j (h : j < ds.length), ds[j] < 2 ^ (n + 1))
    (hm : m < ds.length) (hI : (m + 1) * 2 ^ (n + 1) ≤ 2 ^ 32)
    (hfit : off0 + 4 * ((m + 1) * (16 + 16 * (n + 1))) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ac70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = r)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (m + 1))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' ((m + 1) * (16 + 16 * (n + 1))) off' ptr' →
      s'.pc = 0x22a4bc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = dp → s'.readReg64 (.gpr 20#5) = w20 →
      s'.readReg64 (.gpr 21#5) = w21 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((m + 1) * (16 + 16 * (n + 1))) →
      (s'.readReg64 (.gpr 23#5)).truncate 32 = layer →
      s'.readReg64 (.gpr 24#5) = ptr' → s'.readReg64 (.gpr 29#5) = v29 →
      KeepRegsV [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 48#64) ↦₆₄ w20) ∗ ((s.sp + 32#64) ↦₆₄ w21) ∗
         (memRegion (s.sp + 656#64) 28 ∗
          VMo (s.sp + 416#64) off0 cap' ptr' off' (forsSigF seed sk layer tree kq typ kq n ds 0 (m + 1)) ∗
          ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 ((m + 1) * (16 + 16 * (n + 1)))) ∗
          memRegion (s.sp + 376#64) 16 ∗
          ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
          ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kq) ∗
          (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
          At (s.sp + 448#64) layer tree typ kq w2 w3 ∗
          ((s.sp + 64#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ ((s.sp + 40#64) ↦₆₄ r) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 664#64) ↦₆₄ dp) ∗ Harness.Shake.Xmss16.Cells (s.sp + 448#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 416#64) ↦₆₄ u0) ∗ ((s.sp + 424#64) ↦₆₄ u1) ∗ ((s.sp + 432#64) ↦₆₄ u2) ∗
       ((s.sp + 40#64) ↦₆₄ u3) ∗ ((s.sp + 168#64) ↦₆₄ u4) ∗ ((s.sp + 160#64) ↦₃₂ u5) ∗
       ((s.sp + 64#64) ↦₆₄ u6) ∗
       (memRegion (s.sp + 680#64) 4 ∗ ((s.sp + 656#64) ↦₆₄ c0) ∗ ((s.sp + 672#64) ↦₆₄ l0) ∗
        ((s.sp + 72#64) ↦₆₄ v29) ∗ ((s.sp + 48#64) ↦₆₄ w20) ∗ ((s.sp + 32#64) ↦₆₄ w21) ∗
        HeapAt off0 ∗ memRegion (s.sp + 376#64) 16 ∗
        ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
        (dp ↦ₛ B2.enc ds) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗ F)) post := by
  refine forsEnt s dp tree u0 u1 u2 u3 u4 u6 r layer typ kq w2 w3 u5 n hn _ target post hpc hrun hal
    hx24 hx26 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h19 h20 h22 h23 h24 hk1
  have hv0 := (vmo_empty (s.sp + 416#64) off0 (by omega)).1
  rw [← hsp1]
  rw [goP]
  have e424 : s1.sp + 424#64 = s1.sp + 416#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [e424, ← (vmo_empty (s1.sp + 416#64) off0 (by omega)).2, Harness.Shake.Xmss16.cells_at]
  refine SepWP.weaken_pre (sepConj_mono_left (cells28 _ _ _ _)) ?_
  refine forsLoop hdr hmc hth hfn seed sk hseed hsk layer tree kq typ kq w2 w3 v29 dp ds n hn hdl hds
    _ target post m 0 s1 1#64 off0 0 off0 [] hv0 (by simpa using hfit) (by omega) (by simpa using hI)
    hpc1 hrun1 hal1 h19 h20 h22 h23 h24
    (by rw [hk1.1 25#5 (by decide), hx25, Nat.zero_add]) (by rw [hk1.1 26#5 (by decide), hx26]) ?_
  intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h19' h29' h20' h22' h24' hk2
  rw [← hsp2, goQ]
  refine forsExit s2 w20 w21 _ target post hpc2 hrun2 hal2 ?_
  intro s3 hpc3 hrun3 hal3 hsp3 h20'' h21'' hk3
  have eS : s2.sp = s.sp := hsp2.trans hsp1
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hv2 h22' ⊢
  rw [eS]
  refine hnext s3 cap2 ptr2 off2 hv2 hpc3 hrun3 hal3 (hsp3.trans eS)
    (by rw [hk3.1 19#5 (by decide), h19']) h20'' h21''
    (by rw [hk3.1 22#5 (by decide), h22'])
    (by rw [hk3.1 23#5 (by decide), hk2.1 23#5 (by decide), h23])
    (by rw [hk3.1 24#5 (by decide), h24']) (by rw [hk3.1 29#5 (by decide), h29']) ?_
  refine ⟨fun q hq => ?_, trivial, hk3.2.2.trans (hk2.2.2.trans hk1.2.2)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h <;> subst h <;>
    rw [hk3.1 _ (by decide), hk2.1 _ (by decide), hk1.1 _ (by decide)]

end Harness.Shake.Sign16
