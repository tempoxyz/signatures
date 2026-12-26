/-
The 24-round loop of the harness `permute`: induction on the rounds left, one `round_step` per
round, with the read-only round-constant table focused at cell `k` (generated).
-/
import Harness.Permute.Round
import KeccakBin.Loop
open Arm64 ProofLib KeccakBin KeccakBin.Rot KeccakBin.Round KeccakBin.Loop Harness.Permute.Code Harness.Permute.Round

namespace Harness.Permute.Loop

arm64_proof_prelude

/-- Lanes `L` held in registers at the loop header (the other lanes are in `frame`). -/
def HeaderRegs (s : State) (L : Ref.Lanes) : Prop :=
  s.readReg64 (.gpr 23#5) = rotl (L.getD 0 0) 0 ∧
  s.readReg64 (.gpr 11#5) = rotl (L.getD 2 0) 0 ∧
  s.readReg64 (.gpr 14#5) = rotl (L.getD 3 0) 0 ∧
  s.readReg64 (.gpr 30#5) = rotl (L.getD 5 0) 0 ∧
  s.readReg64 (.gpr 12#5) = rotl (L.getD 6 0) 0 ∧
  s.readReg64 (.gpr 4#5) = rotl (L.getD 7 0) 0 ∧
  s.readReg64 (.gpr 17#5) = rotl (L.getD 8 0) 0 ∧
  s.readReg64 (.gpr 2#5) = rotl (L.getD 10 0) 0 ∧
  s.readReg64 (.gpr 3#5) = rotl (L.getD 11 0) 0 ∧
  s.readReg64 (.gpr 24#5) = rotl (L.getD 12 0) 0 ∧
  s.readReg64 (.gpr 6#5) = rotl (L.getD 14 0) 0 ∧
  s.readReg64 (.gpr 18#5) = rotl (L.getD 15 0) 0 ∧
  s.readReg64 (.gpr 16#5) = rotl (L.getD 16 0) 0 ∧
  s.readReg64 (.gpr 5#5) = rotl (L.getD 17 0) 0 ∧
  s.readReg64 (.gpr 22#5) = rotl (L.getD 18 0) 0 ∧
  s.readReg64 (.gpr 20#5) = rotl (L.getD 19 0) 0 ∧
  s.readReg64 (.gpr 7#5) = rotl (L.getD 20 0) 0 ∧
  s.readReg64 (.gpr 15#5) = rotl (L.getD 21 0) 0 ∧
  s.readReg64 (.gpr 27#5) = rotl (L.getD 22 0) 0 ∧
  s.readReg64 (.gpr 26#5) = rotl (L.getD 23 0) 0 ∧
  s.readReg64 (.gpr 1#5) = rotl (L.getD 24 0) 0

/-- The stack slots the loop body reads and writes. -/
def frame (sp t16 t24 t32 t40 v48 v56 v64 v72 : BitVec 64) : SepProp :=
  ((sp + 16#64) ↦₆₄ t16) ∗ ((sp + 24#64) ↦₆₄ t24) ∗ ((sp + 32#64) ↦₆₄ t32) ∗ ((sp + 40#64) ↦₆₄ t40) ∗ ((sp + 48#64) ↦₆₄ v48) ∗ ((sp + 56#64) ↦₆₄ v56) ∗ ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 72#64) ↦₆₄ v72)

set_option maxHeartbeats 8000000 in
theorem loop (n : Nat) : ∀ (k : Nat) (s : State) (L : Ref.Lanes)
    (sp t16 t24 t32 t40 v48 v56 v64 v72 : BitVec 64) (R : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop),
    k + (n + 1) = 24 → L.length = 25 →
    s.pc = 0x22af6c#64 → s.status = .Running → s.sp = sp → s.spAligned = true →
    HeaderRegs s L → s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (8 * k) → v48 = rotl (L.getD 4 0) 0 → v56 = rotl (L.getD 13 0) 0 → v64 = rotl (L.getD 9 0) 0 → v72 = rotl (L.getD 1 0) 0 →
    (∀ (s' : State) (t16' t24' t32' t40' v48' v56' v64' v72' : BitVec 64),
      v48' = rotl ((roundsFrom k L).getD 4 0) 0 → v56' = rotl ((roundsFrom k L).getD 13 0) 0 → v64' = rotl ((roundsFrom k L).getD 9 0) 0 → v72' = rotl ((roundsFrom k L).getD 1 0) 0 →
      s'.pc = 0x22b1d0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = sp →
      calleeSavedVRegs s' = calleeSavedVRegs s → HeaderRegs s' (roundsFrom k L) →
      SepWP permuteProg target s' (frame sp t16' t24' t32' t40' v48' v56' v64' v72' ∗ (0x200a88#64 ↦₆₄ᵣ* Ref.rc) ∗ R) post) →
    SepWP permuteProg target s (frame sp t16 t24 t32 t40 v48 v56 v64 v72 ∗ (0x200a88#64 ↦₆₄ᵣ* Ref.rc) ∗ R) post := by
  induction n with
  | zero =>
    intro k s L sp t16 t24 t32 t40 v48 v56 v64 v72 R target post hkn hL hpc hrun hsp hal hregs hcnt hv48 hv56 hv64 hv72 hpost
    obtain ⟨h23, h11, h14, h30, h12, h4, h17, h2, h3, h24, h6, h18, h16, h5, h22, h20, h7, h15, h27, h26, h1⟩ := hregs
    subst hv48
    subst hv56
    subst hv64
    subst hv72
    have hk : k < 24 := by omega
    rw [table_focus 0x200a88#64 Ref.rc k (by simpa [Ref.rc] using hk)]
    unfold frame
    simp only [sepConj_assoc]
    refine round_step s sp (Ref.rc.getD k 0#64) k (L.getD 0 0) (L.getD 1 0) (L.getD 2 0) (L.getD 3 0) (L.getD 4 0) (L.getD 5 0) (L.getD 6 0) (L.getD 7 0) (L.getD 8 0) (L.getD 9 0) (L.getD 10 0) (L.getD 11 0) (L.getD 12 0) (L.getD 13 0) (L.getD 14 0) (L.getD 15 0) (L.getD 16 0) (L.getD 17 0) (L.getD 18 0) (L.getD 19 0) (L.getD 20 0) (L.getD 21 0) (L.getD 22 0) (L.getD 23 0) (L.getD 24 0) t16 t24 t32 t40 _ target post
      hpc hrun hsp hal h23 h11 h14 h30 h12 h4 h17 h2 h3 h24 h6 h18 h16 h5 h22 h20 h7 h15 h27 h26 h1 hcnt ?_
    intro s' t16' t24' t32' t40' v48' v56' v64' v72' hv48' hv56' hv64' hv72' hpc' hrun' hal' hsp' hvr' g23 g11 g14 g30 g12 g4 g17 g2 g3 g24 g6 g18 g16 g5 g22 g20 g7 g15 g27 g26 g1 gcnt
    simp only [round_norm] at g23 g11 g14 g30 g12 g4 g17 g2 g3 g24 g6 g18 g16 g5 g22 g20 g7 g15 g27 g26 g1 hv48' hv56' hv64' hv72'
    have hrefold : ((0x200a88#64 + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ Ref.rc.getD k 0#64) ∗
        (pointsToArray 8 (· ↦₆₄ᵣ ·) 0x200a88#64 (Ref.rc.take k) ∗
         (pointsToArray 8 (· ↦₆₄ᵣ ·) (0x200a88#64 + BitVec.ofNat 64 (8 * (k + 1))) (Ref.rc.drop (k + 1)) ∗ R)) =
        (0x200a88#64 ↦₆₄ᵣ* Ref.rc) ∗ R := by
      rw [table_focus 0x200a88#64 Ref.rc k (by simpa [Ref.rc] using hk)]; simp only [sepConj_assoc]
    rw [hrefold]
    have hk23 : k = 23 := by omega
    subst hk23
    rw [counter_eq] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    have hpost' := hpost s' t16' t24' t32' t40' v48' v56' v64' v72'
      (by rw [roundsFrom_succ 23 (by decide), roundsFrom_24]; exact hv48') (by rw [roundsFrom_succ 23 (by decide), roundsFrom_24]; exact hv56') (by rw [roundsFrom_succ 23 (by decide), roundsFrom_24]; exact hv64') (by rw [roundsFrom_succ 23 (by decide), roundsFrom_24]; exact hv72')
      hpc' hrun' hal' hsp' hvr'
      (by rw [roundsFrom_succ 23 (by decide), roundsFrom_24]; exact ⟨g23, g11, g14, g30, g12, g4, g17, g2, g3, g24, g6, g18, g16, g5, g22, g20, g7, g15, g27, g26, g1⟩)
    unfold frame at hpost'
    simpa only [sepConj_assoc] using hpost'
  | succ m ih =>
    intro k s L sp t16 t24 t32 t40 v48 v56 v64 v72 R target post hkn hL hpc hrun hsp hal hregs hcnt hv48 hv56 hv64 hv72 hpost
    obtain ⟨h23, h11, h14, h30, h12, h4, h17, h2, h3, h24, h6, h18, h16, h5, h22, h20, h7, h15, h27, h26, h1⟩ := hregs
    subst hv48
    subst hv56
    subst hv64
    subst hv72
    have hk : k < 24 := by omega
    rw [table_focus 0x200a88#64 Ref.rc k (by simpa [Ref.rc] using hk)]
    unfold frame
    simp only [sepConj_assoc]
    refine round_step s sp (Ref.rc.getD k 0#64) k (L.getD 0 0) (L.getD 1 0) (L.getD 2 0) (L.getD 3 0) (L.getD 4 0) (L.getD 5 0) (L.getD 6 0) (L.getD 7 0) (L.getD 8 0) (L.getD 9 0) (L.getD 10 0) (L.getD 11 0) (L.getD 12 0) (L.getD 13 0) (L.getD 14 0) (L.getD 15 0) (L.getD 16 0) (L.getD 17 0) (L.getD 18 0) (L.getD 19 0) (L.getD 20 0) (L.getD 21 0) (L.getD 22 0) (L.getD 23 0) (L.getD 24 0) t16 t24 t32 t40 _ target post
      hpc hrun hsp hal h23 h11 h14 h30 h12 h4 h17 h2 h3 h24 h6 h18 h16 h5 h22 h20 h7 h15 h27 h26 h1 hcnt ?_
    intro s' t16' t24' t32' t40' v48' v56' v64' v72' hv48' hv56' hv64' hv72' hpc' hrun' hal' hsp' hvr' g23 g11 g14 g30 g12 g4 g17 g2 g3 g24 g6 g18 g16 g5 g22 g20 g7 g15 g27 g26 g1 gcnt
    simp only [round_norm] at g23 g11 g14 g30 g12 g4 g17 g2 g3 g24 g6 g18 g16 g5 g22 g20 g7 g15 g27 g26 g1 hv48' hv56' hv64' hv72'
    have hrefold : ((0x200a88#64 + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ Ref.rc.getD k 0#64) ∗
        (pointsToArray 8 (· ↦₆₄ᵣ ·) 0x200a88#64 (Ref.rc.take k) ∗
         (pointsToArray 8 (· ↦₆₄ᵣ ·) (0x200a88#64 + BitVec.ofNat 64 (8 * (k + 1))) (Ref.rc.drop (k + 1)) ∗ R)) =
        (0x200a88#64 ↦₆₄ᵣ* Ref.rc) ∗ R := by
      rw [table_focus 0x200a88#64 Ref.rc k (by simpa [Ref.rc] using hk)]; simp only [sepConj_assoc]
    rw [hrefold]
    have hk23 : k < 23 := by omega
    rw [counter_ne k hk23] at hpc'
    simp only [↓reduceIte] at hpc'
    rw [counter_succ] at gcnt
    have := ih (k + 1) s' (Ref.round L (Ref.rc.getD k 0#64)) sp t16' t24' t32' t40' v48' v56' v64' v72' R target post
      (by omega) (round_length _ _) hpc' hrun' hsp' hal' ⟨g23, g11, g14, g30, g12, g4, g17, g2, g3, g24, g6, g18, g16, g5, g22, g20, g7, g15, g27, g26, g1⟩ gcnt hv48' hv56' hv64' hv72'
      (fun s'' t16'' t24'' t32'' t40'' v48'' v56'' v64'' v72'' x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
        hpost s'' t16'' t24'' t32'' t40'' v48'' v56'' v64'' v72'' (by rw [roundsFrom_succ k hk]; exact x0) (by rw [roundsFrom_succ k hk]; exact x1) (by rw [roundsFrom_succ k hk]; exact x2) (by rw [roundsFrom_succ k hk]; exact x3)
          x4 x5 x6 x7 (x8.trans hvr') (by rw [roundsFrom_succ k hk]; exact x9))
    unfold frame at this
    simpa only [sepConj_assoc] using this

end Harness.Permute.Loop
