/-
`fors_pk_from_sig::<32>`'s tree loop (`0x230b94` .. `0x230b80`): every tree's root, in order,
absorbed into the roots sponge at `sp + 0x70`.
-/
import Harness.Shake.Fpk32Tree
import Harness.Shake.Fpk16Trees
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Fpk32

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

theorem mask31' : ∀ a < 32,
    BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&& 31#64 = BitVec.ofNat 64 a := by
  decide

set_option maxHeartbeats 8000000 in
/-- `0x230b80`: the next tree's index, the shift amount, and the exit test. -/
theorem kstep (s : State) (i K a : Nat) (hK : K < 2 ^ 32) (hi : i < K) (ha32 : a < 32)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 K)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230b80#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = K then 0x2310fc#64 else 0x230b94#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (i + 1) → KeepRegs (29#5 :: KS) s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post := by
  have hcode := fpk32_hasCode
  wp_sym_steps 5
  rw [add1]
  have hbeq : (BitVec.ofNat 64 (i + 1) == BitVec.ofNat 64 K) = decide (i + 1 = K) := by
    by_cases h : i + 1 = K
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hbeq, mask31' a ha32]
  refine hnext _ (by by_cases h : i + 1 = K <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

theorem off_succ (i a : Nat) : 32 * (i * (a + 1)) + 32 + 32 * a = 32 * ((i + 1) * (a + 1)) := by
  rw [Nat.add_mul, Nat.one_mul]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- The tree loop from tree `i` to the last, `K - 1`. -/
theorem trees (hmc : MemcpyOk) (h32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 Start32.start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (s : State) (sigp seedp dp tree z : BitVec 64) (sig seed node junk ob : List (BitVec 8)) (ds : List Nat)
    (hseed : seed.length = 32) (hnode : node.length = 32) (hjunk : junk.length = 32)
    (hob : ob.length = 32)
    (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat) (hk : k < 136)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (i a b0 K : Nat)
    (ha0 : 0 < a) (ha32 : a < 32) (hK : K = ds.length) (hiK : i < K) (hK32 : K < 2 ^ 32)
    (hdsall : ∀ j (hj : j < ds.length), ds[j] < 2 ^ a) (hKa : K * 2 ^ a ≤ 2 ^ 32)
    (hsig : 32 * (K * (a + 1)) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230b94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 i)
    (hx29 : s.readReg64 (.gpr 29#5) = dp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 K)
    (h19 : s.readReg64 (.gpr 19#5) = s.sp + 112#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 352#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 832#64)
    (h22 : s.readReg64 (.gpr 22#5) = s.sp + 320#64) (h24 : s.readReg64 (.gpr 24#5) = s.sp + 416#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 624#64)
    (hnext : ∀ (s' : State) (w40 : BitVec 64) (b' : Nat) (node' junk' ob' : List (BitVec 8))
        (l : BitVec 32) (t : BitVec 64) (ty kk w2 w3 : BitVec 32),
      node'.length = 32 → junk'.length = 32 → ob'.length = 32 →
      s'.pc = 0x2310fc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = dp → KeepRegsV KS s s' →
      SepWP Harness.Text.textProg target s'
        (TB s.sp sigp seedp dp sig seed tree layer typ kp ds a w40 b' node' junk' ob'
          (Sponge.absorbL (A, k) (rootsFrom seed layer tree typ kp sig ds a i (K - i))).1
          (Sponge.absorbL (A, k) (rootsFrom seed layer tree typ kp sig ds a i (K - i))).2
          l t ty kk w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (TB s.sp sigp seedp dp sig seed tree layer typ kp ds a z b0 node junk ob A k l0 t0 ty0 k0 h0 i0 F)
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
  refine tree_body hmc h32 hth s sigp seedp dp tree z sig seed node junk ob ds hseed hnode hjunk hob
    A hA k hk layer typ kp l0 t0 ty0 k0 h0 i0 i a b0 ha0 ha32 hi hdi (by omega) hti (by omega) hsl
    _ target post hpc hrun hal hx9 hx10 hx29 hx23 h19 h20 h21 h22 h24 h28 ?_
  intro s1 junk' hj' hpc1 hrun1 hal1 hsp1 h29a hk1
  have e23 : s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a := by rw [hk1.1 23#5 (by decide), hx23]
  have e27 : s1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 K := by rw [hk1.1 27#5 (by decide), hx27]
  wp_reframe [(s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i]
  rw [← hsp1]
  refine kstep s1 i K a hK32 hiK ha32 e23 e27 _ target post hpc1 hrun1 hal1 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 h9b h10b hk2
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  have hk12 : KeepRegsV KS s s2 := hk1.trans (KeepRegs.mono (by decide) hk2).toV
  have e29 : s2.readReg64 (.gpr 29#5) = dp := by rw [hk2.1 29#5 (by decide), h29a]
  rw [hsp1]
  by_cases hlast : i + 1 = K
  · rw [if_pos hlast] at hpc2
    refine SepWP.weaken_pre ?_ (hnext s2 (BitVec.ofNat 64 i) (i * (a + 1) + 1)
      (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 junk' (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 layer tree typ kp (BitVec.ofNat 32 a) (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) hroot hj' hroot
      hpc2 hrun2 hal2 hs2 e29 hk12)
    rw [show K - i = 0 + 1 by omega, rootsFrom_cons, Fpk16.getD_at ds i hi]
    simp only [rootsFrom, List.range'_zero, List.flatMap_nil, List.append_nil]
    sep_entail
  · rw [if_neg hlast] at hpc2
    refine SepWP.weaken_pre ?_ (trees hmc h32 hth s2 sigp seedp dp tree (BitVec.ofNat 64 i) sig seed
      (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 junk' (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).1 ds hseed hroot hj' hroot _ hA' _ hk' layer typ kp layer tree typ kp
      (BitVec.ofNat 32 a) (BitVec.ofNat 32 (rootN seed layer tree typ kp sig a (i * (a + 1)) (ds[i] + i * 2 ^ a)).2) (i + 1) a (i * (a + 1) + 1) K ha0 ha32
      hK (by omega) hK32 hdsall hKa hsig hsl F target post hpc2 hrun2 hal2 h9b h10b e29
      (by rw [hk12.1 23#5 (by decide), hx23]) (by rw [hk12.1 27#5 (by decide), hx27])
      (by rw [hk12.1 19#5 (by decide), h19, hs2])
      (by rw [hk12.1 20#5 (by decide), h20, hs2]) (by rw [hk12.1 21#5 (by decide), h21, hs2])
      (by rw [hk12.1 22#5 (by decide), h22, hs2]) (by rw [hk12.1 24#5 (by decide), h24, hs2])
      (by rw [hk12.1 28#5 (by decide), h28, hs2]) ?_)
    · rw [hs2]; sep_entail
    intro s' w40 b' node' junk'' ob' l' t' ty' kk' w2' w3' hn' hj'' ho' hpc' hrun' hal' hsp' h29' hk'
    refine SepWP.weaken_pre ?_ (hnext s' w40 b' node' junk'' ob' l' t' ty' kk' w2' w3' hn' hj'' ho'
      hpc' hrun' hal' (hsp'.trans hs2) h29' (hk12.trans hk'))
    rw [hs2, show K - i = (K - (i + 1)) + 1 by omega, rootsFrom_cons, Fpk16.getD_at ds i hi,
      Sponge.absorbL_append]
    exact Entails.refl _
termination_by K - i
decreasing_by omega

end Harness.Shake.Fpk32
