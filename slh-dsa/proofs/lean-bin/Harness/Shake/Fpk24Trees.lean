/-
`fors_pk_from_sig::<24>`'s tree loop (`0x22e2b4` .. `0x22e2a0`): every tree's root, in order,
absorbed into the roots sponge at `sp + 104`.
-/
import Harness.Shake.Fpk24Tree
import Harness.Shake.Fpk16Trees
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start24 Harness.Alloc
open Harness.Shake.Xmss16 (Cells cells_at at_mem sepWP_mem28 atom_weaken f512)

namespace Harness.Shake.Fpk24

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

/-- What the loop head keeps. -/
abbrev KTS : List (BitVec 5) :=
  [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 8000000 in
/-- `0x22e2a0`: the next tree's index, the shift amount, and the exit test. -/
theorem kstep (s : State) (i K a : Nat) (hK : K < 2 ^ 32) (hi : i < K) (ha24 : a < 24)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 K)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e2a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = K then 0x22e7f0#64 else 0x22e2b4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (i + 1) → KeepRegs KTS s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post := by
  have hcode := fpk24_hasCode
  wp_sym_steps 5
  rw [add1]
  have hbeq : (BitVec.ofNat 64 (i + 1) == BitVec.ofNat 64 K) = decide (i + 1 = K) := by
    by_cases h : i + 1 = K
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  rw [hbeq, Harness.Shake.Fpk16.mask31 a ha24]
  refine hnext _ (by by_cases h : i + 1 = K <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- The tree loop from tree `i` to the last, `K - 1`. -/
theorem trees (hmc : MemcpyOk) (hst : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (sigp seedp dp tree z : BitVec 64) (sig seed node junk : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 24) (hnode : node.length = 24) (hjunk : junk.length = 24)
    (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat) (hk : k < 136)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (b0 i a K : Nat)
    (ha0 : 0 < a) (ha24 : a < 24) (hK : K = ds.length) (hiK : i < K) (hK32 : K < 2 ^ 32)
    (hdsall : ∀ j (hj : j < ds.length), ds[j] < 2 ^ a) (hKa : K * 2 ^ a ≤ 2 ^ 32)
    (hsig : 24 * (K * (a + 1)) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e2b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 a)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 i)
    (hx29 : s.readReg64 (.gpr 29#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 K)
    (h19 : s.readReg64 (.gpr 19#5) = s.sp + 104#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 336#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 312#64)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 392#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 808#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ (s' : State) (node' junk' : List (BitVec 8)) (l : BitVec 32) (t : BitVec 64)
        (ty kk w2 w3 : BitVec 32) (z' : BitVec 64) (b' : Nat), node'.length = 24 → junk'.length = 24 →
      s'.pc = 0x22e7f0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = dp → KeepRegsV KT s s' →
      SepWP Harness.Text.textProg target s'
        (TB s.sp sigp seedp dp sig seed tree layer typ kp ds a z' b' node' junk'
          (Sponge.absorbL (A, k) (rootsFrom seed layer tree typ kp sig ds a i (K - i))).1
          (Sponge.absorbL (A, k) (rootsFrom seed layer tree typ kp sig ds a i (K - i))).2
          l t ty kk w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (TB s.sp sigp seedp dp sig seed tree layer typ kp ds a z b0 node junk A k l0 t0 ty0 k0 h0 i0 F)
      post := by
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
  refine tree_body hmc hst hth s sigp seedp dp tree z sig seed node junk ds hseed hnode hjunk A hA k hk
    layer typ kp l0 t0 ty0 k0 h0 i0 b0 i a ha0 ha24 hi hdi (by omega) hti (by omega) hsl
    _ target post hpc hrun hal hx8 hx11 hx29 hx23 h19 h20 h22 h24 h21 h28 ?_
  intro s1 junk' l t ty kk w2 w3 hj' hpc1 hrun1 hal1 hsp1 h29a hk1
  have e23 : s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a := by rw [hk1.1 23#5 (by decide), hx23]
  have e27 : s1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 K := by rw [hk1.1 27#5 (by decide), hx27]
  wp_reframe [(s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 i]
  rw [← hsp1]
  refine kstep s1 i K a hK32 hiK ha24 e23 e27 _ target post hpc1 hrun1 hal1 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 h8b h11b hk2
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  have hk12 : KeepRegsV KT s s2 := hk1.trans (KeepRegsV.mono (by decide) hk2.toV)
  have e29 : s2.readReg64 (.gpr 29#5) = dp := by rw [hk2.1 29#5 (by decide), h29a]
  rw [hsp1]
  by_cases hlast : i + 1 = K
  · rw [if_pos hlast] at hpc2
    refine SepWP.weaken_pre ?_ (hnext s2 _ junk' l t ty kk w2 w3 (BitVec.ofNat 64 i) (i * (a + 1) + 1) hroot hj'
      hpc2 hrun2 hal2 hs2 e29 hk12)
    rw [show K - i = 0 + 1 by omega, rootsFrom_cons, Harness.Shake.Fpk16.getD_at ds i hi]
    simp only [rootsFrom, List.range'_zero, List.flatMap_nil, List.append_nil]
    sep_entail
  · rw [if_neg hlast] at hpc2
    refine SepWP.weaken_pre ?_ (trees hmc hst hth s2 sigp seedp dp tree (BitVec.ofNat 64 i) sig seed _
      junk' ds hseed hroot hj' _ hA' _ hk' layer typ kp l t ty kk w2 w3 (i * (a + 1) + 1) (i + 1) a K ha0 ha24 hK
      (by omega) hK32 hdsall hKa hsig hsl F target post hpc2 hrun2 hal2 h8b h11b e29
      (by rw [hk12.1 23#5 (by decide), hx23]) (by rw [hk12.1 27#5 (by decide), hx27])
      (by rw [hk12.1 19#5 (by decide), h19, hs2])
      (by rw [hk12.1 20#5 (by decide), h20, hs2]) (by rw [hk12.1 22#5 (by decide), h22, hs2])
      (by rw [hk12.1 24#5 (by decide), h24, hs2]) (by rw [hk12.1 21#5 (by decide), h21, hs2])
      (by rw [hk12.1 28#5 (by decide), h28, hs2]) ?_)
    · rw [hs2]; sep_entail
    intro s' node' junk'' l' t' ty' kk' w2' w3' z' b' hn' hj'' hpc' hrun' hal' hsp' h29' hk'
    refine SepWP.weaken_pre ?_ (hnext s' node' junk'' l' t' ty' kk' w2' w3' z' b' hn' hj'' hpc' hrun'
      hal' (hsp'.trans hs2) h29' (hk12.trans hk'))
    rw [hs2, show K - i = (K - (i + 1)) + 1 by omega, rootsFrom_cons,
      Harness.Shake.Fpk16.getD_at ds i hi, Sponge.absorbL_append]
    exact Entails.refl _
termination_by K - i
decreasing_by omega

end Harness.Shake.Fpk24
