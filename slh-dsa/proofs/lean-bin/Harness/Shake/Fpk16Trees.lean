/-
`fors_pk_from_sig::<16>`'s tree loop (`0x22ba18` .. `0x22ba00`): every tree's root, in order,
absorbed into the roots sponge at `sp + 0xc0`.
-/
import Harness.Shake.Fpk16Tree
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- The roots of trees `i .. i + n - 1`, concatenated. -/
def rootsFrom (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (ds : List Nat) (a i n : Nat) : List (BitVec 8) :=
  (List.range' i n).flatMap fun j =>
    (rootN seed layer tree typ kp sig a (j * (a + 1)) (ds.getD j 0 + j * 2 ^ a)).1

theorem rootsFrom_cons (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sig : List (BitVec 8)) (ds : List Nat) (a i n : Nat) :
    rootsFrom seed layer tree typ kp sig ds a i (n + 1) =
      (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds.getD i 0 + i * 2 ^ a)).1 ++
        rootsFrom seed layer tree typ kp sig ds a (i + 1) n := by
  simp only [rootsFrom]; rw [List.range'_succ, List.flatMap_cons]

theorem getD_at (ds : List Nat) (i : Nat) (h : i < ds.length) : ds.getD i 0 = ds[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem mask31 : ∀ a < 24,
    BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&& 31#64 = BitVec.ofNat 64 a := by
  decide

/-- What the loop head keeps. -/
abbrev KT : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 25#5, 27#5, 28#5]

set_option maxHeartbeats 8000000 in
/-- `0x22ba00`: the next tree's index, the shift amount, and the exit test. -/
theorem kstep (s : State) (i K a : Nat) (hK : K < 2 ^ 32) (hi : i < K) (ha24 : a < 24)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ba00#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = K then 0x22be2c#64 else 0x22ba18#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (i + 1) → KeepRegs KT s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗ ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 K) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗ ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 K) ∗ F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 6
  rw [add1]
  have hbeq : (BitVec.ofNat 64 (i + 1) == BitVec.ofNat 64 K) = decide (i + 1 = K) := by
    by_cases h : i + 1 = K
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  rw [hbeq, mask31 a ha24]
  refine hnext _ (by by_cases h : i + 1 = K <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]


theorem off_succ (i a : Nat) : 16 * (i * (a + 1)) + 16 + 16 * (a + 1) = 16 * ((i + 1) * (a + 1)) + 16 := by
  rw [Nat.add_mul, Nat.one_mul]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- The tree loop from tree `i` to the last, `K - 1`. -/
theorem trees (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (s : State) (sigp seedp dp tree z : BitVec 64) (sig seed node junk : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 16) (hnode : node.length = 16) (hjunk : junk.length = 16)
    (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat) (hk : k < 136)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32) (i a K : Nat)
    (ha0 : 0 < a) (ha24 : a < 24) (hK : K = ds.length) (hiK : i < K) (hK32 : K < 2 ^ 32)
    (hdsall : ∀ j (hj : j < ds.length), ds[j] < 2 ^ a) (hKa : K * 2 ^ a ≤ 2 ^ 32)
    (hsig : 16 * (K * (a + 1)) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ba18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 i)
    (hx21 : s.readReg64 (.gpr 21#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (h25 : (s.readReg64 (.gpr 25#5)).truncate 32 = layer)
    (h29 : (s.readReg64 (.gpr 29#5)).truncate 32 = kp)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 416#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 400#64)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 464#64) (h28 : s.readReg64 (.gpr 28#5) = s.sp + 192#64)
    (hnext : ∀ (s' : State) (node' junk' : List (BitVec 8)) (l : BitVec 32) (t : BitVec 64)
        (ty kk w2 w3 : BitVec 32) (z' : BitVec 64), node'.length = 16 → junk'.length = 16 →
      s'.pc = 0x22be2c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      KeepRegs [20#5, 22#5, 23#5, 25#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (TB s.sp sigp seedp dp sig seed tree typ ds a z' node' junk'
          (Sponge.absorbL (A, k) (rootsFrom seed layer tree typ kp sig ds a i (K - i))).1
          (Sponge.absorbL (A, k) (rootsFrom seed layer tree typ kp sig ds a i (K - i))).2
          l t ty kk w2 w3 (((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 K) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (TB s.sp sigp seedp dp sig seed tree typ ds a z node junk A k l0 t0 ty0 k0 h0 i0
        (((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 K) ∗ F)) post := by
  have hi : i < ds.length := hK ▸ hiK
  have hdi := hdsall i hi
  have hle : (i + 1) * (a + 1) ≤ K * (a + 1) := Nat.mul_le_mul_right _ (by omega)
  have hle2 : (i + 1) * 2 ^ a ≤ K * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hle hle2
  have hti : ds[i] + i * 2 ^ a < 2 ^ 32 := by omega
  have hroot := rootN_length seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)
  have hA' := Sponge.absorbL_length (A, k)
    (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 hA
  have hk' := Sponge.absorbL_pos (A, k)
    (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 hk
  refine tree_body hmc h16 hth s sigp seedp dp tree z sig seed node junk ds hseed hnode hjunk A hA k hk
    layer typ kp l0 t0 ty0 k0 h0 i0 i a ha0 ha24 hi hdi (by omega) hti (by omega) hsl
    _ target post hpc hrun hal hx9 hx10 hx21 hx23 h25 h29 h20 h22 h27 h28 ?_
  intro s1 junk' l t ty kk w2 w3 hj' hpc1 hrun1 hal1 hsp1 h21a hk1
  have e23 : s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a := by rw [hk1.1 23#5 (by decide), hx23]
  wp_reframe [(s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i, (s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 K]
  simp only [sepConj_assoc]
  rw [← hsp1]
  refine kstep s1 i K a hK32 hiK ha24 e23 _ target post hpc1 hrun1 hal1 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 h9b h10b hk2
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  have hk12 : KeepRegs [20#5, 22#5, 23#5, 25#5, 27#5, 28#5] s s2 :=
    hk1.trans (KeepRegs.mono (by decide) hk2)
  rw [hsp1]
  by_cases hlast : i + 1 = K
  · rw [if_pos hlast] at hpc2
    refine SepWP.weaken_pre ?_ (hnext s2 _ junk' l t ty kk w2 w3 (BitVec.ofNat 64 i) hroot hj'
      hpc2 hrun2 hal2 hs2 hk12)
    rw [show K - i = 0 + 1 by omega, rootsFrom_cons, getD_at ds i hi]
    simp only [rootsFrom, List.range'_zero, List.flatMap_nil, List.append_nil]
    sep_entail
  · rw [if_neg hlast] at hpc2
    have e29 : s2.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) := by simpa [wp_norm] using hk12.2.1
    refine SepWP.weaken_pre ?_ (trees hmc h16 hth s2 sigp seedp dp tree (BitVec.ofNat 64 i) sig seed _ junk'
      ds hseed hroot hj' _ hA' _ hk' layer typ kp l t ty kk w2 w3 (i + 1) a K ha0 ha24 hK (by omega) hK32
      hdsall hKa hsig hsl F target post hpc2 hrun2 hal2 h9b h10b
      (by rw [hk2.1 21#5 (by decide), h21a])
      (by rw [hk12.1 23#5 (by decide), hx23]) (by rw [hk12.1 25#5 (by decide), h25])
      (by rw [e29, h29])
      (by rw [hk12.1 20#5 (by decide), h20, hs2]) (by rw [hk12.1 22#5 (by decide), h22, hs2])
      (by rw [hk12.1 27#5 (by decide), h27, hs2]) (by rw [hk12.1 28#5 (by decide), h28, hs2]) ?_)
    · rw [hs2]; sep_entail
    intro s' node' junk'' l' t' ty' kk' w2' w3' z' hn' hj'' hpc' hrun' hal' hsp' hk'
    refine SepWP.weaken_pre ?_ (hnext s' node' junk'' l' t' ty' kk' w2' w3' z' hn' hj'' hpc' hrun' hal'
      (hsp'.trans hs2) (hk12.trans hk'))
    rw [hs2, show K - i = (K - (i + 1)) + 1 by omega, rootsFrom_cons, getD_at ds i hi,
      Sponge.absorbL_append]
    exact Entails.refl _
termination_by K - i
decreasing_by omega

end Harness.Shake.Fpk16
