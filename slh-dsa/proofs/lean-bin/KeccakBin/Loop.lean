/-
The 24-round loop: induction on the rounds left, one `round_step` per round, with the
read-only round-constant table focused at cell `k`.
-/
import KeccakBin.Round

namespace KeccakBin.Loop
open Arm64 ProofLib KeccakBin.Code KeccakBin.Rot KeccakBin KeccakBin.Round

arm64_proof_prelude

/-- Rounds `k .. 23` applied to `L`. -/
def roundsFrom (k : Nat) (L : Ref.Lanes) : Ref.Lanes := (Ref.rc.drop k).foldl Ref.round L

/-- Lanes `L` held at the loop header, each rotated left by `64 - OFF[i]` (lane 9 is on the stack). -/
def HeaderRegs (s : State) (L : Ref.Lanes) : Prop :=
  s.readReg64 .x5 = rotl (L.getD 0 0) 0 ∧
  s.readReg64 .x6 = rotl (L.getD 1 0) 20 ∧
  s.readReg64 .x18 = rotl (L.getD 2 0) 21 ∧
  s.readReg64 .x12 = rotl (L.getD 3 0) 43 ∧
  s.readReg64 .x21 = rotl (L.getD 4 0) 50 ∧
  s.readReg64 .x1 = rotl (L.getD 5 0) 36 ∧
  s.readReg64 .x17 = rotl (L.getD 6 0) 44 ∧
  s.readReg64 .x16 = rotl (L.getD 7 0) 61 ∧
  s.readReg64 .x22 = rotl (L.getD 8 0) 19 ∧
  s.readReg64 .x10 = rotl (L.getD 10 0) 63 ∧
  s.readReg64 .x14 = rotl (L.getD 11 0) 58 ∧
  s.readReg64 .x4 = rotl (L.getD 12 0) 39 ∧
  s.readReg64 .x2 = rotl (L.getD 13 0) 56 ∧
  s.readReg64 .x9 = rotl (L.getD 14 0) 46 ∧
  s.readReg64 .x24 = rotl (L.getD 15 0) 37 ∧
  s.readReg64 .x23 = rotl (L.getD 16 0) 28 ∧
  s.readReg64 .x20 = rotl (L.getD 17 0) 54 ∧
  s.readReg64 .x7 = rotl (L.getD 18 0) 49 ∧
  s.readReg64 .x3 = rotl (L.getD 19 0) 8 ∧
  s.readReg64 .x27 = rotl (L.getD 20 0) 2 ∧
  s.readReg64 .x26 = rotl (L.getD 21 0) 9 ∧
  s.readReg64 .x25 = rotl (L.getD 22 0) 25 ∧
  s.readReg64 .x28 = rotl (L.getD 23 0) 23 ∧
  s.readReg64 .x19 = rotl (L.getD 24 0) 62

/-- The stack slots `[sp, sp + 64)` that the loop body reads and writes. -/
def frame (sp p t1 t2 t3 t4 c lr v56 : BitVec 64) : SepProp :=
  (sp ↦₆₄ p) ∗ ((sp + 8#64) ↦₆₄ t1) ∗ ((sp + 16#64) ↦₆₄ t2) ∗ ((sp + 24#64) ↦₆₄ t3) ∗
  ((sp + 32#64) ↦₆₄ t4) ∗ ((sp + 40#64) ↦₆₄ c) ∗ ((sp + 48#64) ↦₆₄ lr) ∗ ((sp + 56#64) ↦₆₄ v56)

theorem pointsToWords64RO_eq_pointsToArray (ptr : BitVec 64) (ws : List (BitVec 64)) :
    (ptr ↦₆₄ᵣ* ws) = pointsToArray 8 (· ↦₆₄ᵣ ·) ptr ws := by
  induction ws generalizing ptr with
  | nil => rw [pointsToWords64RO_nil, pointsToArray_nil]
  | cons w ws ih => rw [pointsToWords64RO_cons, pointsToArray_cons, ih (ptr + 8#64)]

/-- Focus cell `i` of a read-only word table. -/
theorem table_focus (ptr : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (ptr ↦₆₄ᵣ* ws) = ((ptr + BitVec.ofNat 64 (8 * i)) ↦₆₄ᵣ ws.getD i 0#64) ∗
      (pointsToArray 8 (· ↦₆₄ᵣ ·) ptr (ws.take i) ∗
       pointsToArray 8 (· ↦₆₄ᵣ ·) (ptr + BitVec.ofNat 64 (8 * (i + 1))) (ws.drop (i + 1))) := by
  rw [pointsToWords64RO_eq_pointsToArray]; exact pointsToArray_focus 8 (· ↦₆₄ᵣ ·) ptr ws i hi

/-- `round` only reads lanes by index, so it cannot tell `L` from its first 25 lanes. -/
theorem round_norm (L : Ref.Lanes) (r : BitVec 64) :
    Ref.round [L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0, L.getD 4 0, L.getD 5 0, L.getD 6 0, L.getD 7 0, L.getD 8 0, L.getD 9 0, L.getD 10 0, L.getD 11 0, L.getD 12 0, L.getD 13 0, L.getD 14 0, L.getD 15 0, L.getD 16 0, L.getD 17 0, L.getD 18 0, L.getD 19 0, L.getD 20 0, L.getD 21 0, L.getD 22 0, L.getD 23 0, L.getD 24 0] r = Ref.round L r := by
  rfl

theorem eta25 (L : Ref.Lanes) (hL : L.length = 25) : [L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0, L.getD 4 0, L.getD 5 0, L.getD 6 0, L.getD 7 0, L.getD 8 0, L.getD 9 0, L.getD 10 0, L.getD 11 0, L.getD 12 0, L.getD 13 0, L.getD 14 0, L.getD 15 0, L.getD 16 0, L.getD 17 0, L.getD 18 0, L.getD 19 0, L.getD 20 0, L.getD 21 0, L.getD 22 0, L.getD 23 0, L.getD 24 0] = L := by
  apply List.ext_getElem (by simp [hL])
  intro i h1 h2
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rcases i with _ | i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  simp at h1; omega

theorem round_length (L : Ref.Lanes) (r : BitVec 64) : (Ref.round L r).length = 25 := by
  simp [Ref.round, Ref.iota]

theorem roundsFrom_succ (k : Nat) (hk : k < 24) (L : Ref.Lanes) :
    roundsFrom k L = roundsFrom (k + 1) (Ref.round L (Ref.rc.getD k 0)) := by
  unfold roundsFrom
  rw [List.drop_eq_getD_cons Ref.rc k 0 (by simpa [Ref.rc] using hk)]
  rfl

theorem roundsFrom_24 (L : Ref.Lanes) : roundsFrom 24 L = L := rfl

theorem counter_succ (k : Nat) : BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem counter_ne (k : Nat) (hk : k < 23) : (BitVec.ofNat 64 (8 * k) + 8#64 != 192#64) = true := by
  rw [counter_succ]
  simp only [bne_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  simp at this; omega

theorem counter_eq : (BitVec.ofNat 64 (8 * 23) + 8#64 != 192#64) = false := by decide

set_option maxHeartbeats 4000000 in
theorem loop (n : Nat) : ∀ (k : Nat) (s : State) (L : Ref.Lanes)
    (sp p t1 t2 t3 t4 lr v56 : BitVec 64) (R : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop),
    k + (n + 1) = 24 → L.length = 25 →
    s.pc = 0x22e634#64 → s.status = .Running → s.sp = sp → s.spAligned = true →
    HeaderRegs s L → v56 = rotl (L.getD 9 0) 3 →
    (∀ (s' : State) (t1' t2' t3' t4' c' v56' : BitVec 64),
      s'.pc = 0x22e894#64 → s'.status = .Running → s'.spAligned = true → s'.sp = sp →
      s'.readReg64 .fp = s.readReg64 .fp → calleeSavedVRegs s' = calleeSavedVRegs s →
      HeaderRegs s' (roundsFrom k L) → v56' = rotl ((roundsFrom k L).getD 9 0) 3 →
      SepWP permuteProg target s'
        (frame sp p t1' t2' t3' t4' c' lr v56' ∗ (0x204038#64 ↦₆₄ᵣ* Ref.rc) ∗ R) post) →
    SepWP permuteProg target s
      (frame sp p t1 t2 t3 t4 (BitVec.ofNat 64 (8 * k)) lr v56 ∗ (0x204038#64 ↦₆₄ᵣ* Ref.rc) ∗ R)
      post := by
  induction n with
  | zero =>
    intro k s L sp p t1 t2 t3 t4 lr v56 R target post hkn hL hpc hrun hsp hal hregs hv56 hpost
    obtain ⟨h5, h6, h18, h12, h21, h1, h17, h16, h22, h10, h14, h4, h2, h9, h24, h23, h20, h7, h3, h27, h26, h25, h28, h19⟩ := hregs
    subst hv56
    have hk : k < 24 := by omega
    rw [table_focus 0x204038#64 Ref.rc k (by simpa [Ref.rc] using hk)]
    unfold frame
    simp only [sepConj_assoc]
    refine round_step s sp p t1 t2 t3 t4 lr (Ref.rc.getD k 0#64) k (L.getD 0 0) (L.getD 1 0) (L.getD 2 0) (L.getD 3 0) (L.getD 4 0) (L.getD 5 0) (L.getD 6 0) (L.getD 7 0) (L.getD 8 0) (L.getD 9 0) (L.getD 10 0) (L.getD 11 0) (L.getD 12 0) (L.getD 13 0) (L.getD 14 0) (L.getD 15 0) (L.getD 16 0) (L.getD 17 0) (L.getD 18 0) (L.getD 19 0) (L.getD 20 0) (L.getD 21 0) (L.getD 22 0) (L.getD 23 0) (L.getD 24 0) _ target post
      hpc hrun hsp hal h5 h6 h18 h12 h21 h1 h17 h16 h22 h10 h14 h4 h2 h9 h24 h23 h20 h7 h3 h27 h26 h25 h28 h19 ?_
    intro s' t1' t2' t3' t4' v56' hv56' hpc' hrun' hal' hsp' hfp' hvr' g5 g6 g18 g12 g21 g1 g17 g16 g22 g10 g14 g4 g2 g9 g24 g23 g20 g7 g3 g27 g26 g25 g28 g19 
    simp only [round_norm] at g5 g6 g18 g12 g21 g1 g17 g16 g22 g10 g14 g4 g2 g9 g24 g23 g20 g7 g3 g27 g26 g25 g28 g19 hv56'
    have hrefold : ((0x204038#64 + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ Ref.rc.getD k 0#64) ∗
        (pointsToArray 8 (· ↦₆₄ᵣ ·) 0x204038#64 (Ref.rc.take k) ∗
         (pointsToArray 8 (· ↦₆₄ᵣ ·) (0x204038#64 + BitVec.ofNat 64 (8 * (k + 1))) (Ref.rc.drop (k + 1)) ∗ R)) =
        (0x204038#64 ↦₆₄ᵣ* Ref.rc) ∗ R := by
      rw [table_focus 0x204038#64 Ref.rc k (by simpa [Ref.rc] using hk)]; simp only [sepConj_assoc]
    rw [hrefold]
    have hk23 : k = 23 := by omega
    subst hk23
    rw [counter_eq] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    have hpost' := hpost s' t1' t2' t3' t4' (BitVec.ofNat 64 (8 * 23) + 8#64) v56' hpc' hrun' hal' hsp' hfp' hvr'
      (by rw [roundsFrom_succ 23 (by decide), roundsFrom_24]; exact ⟨g5, g6, g18, g12, g21, g1, g17, g16, g22, g10, g14, g4, g2, g9, g24, g23, g20, g7, g3, g27, g26, g25, g28, g19⟩)
      (by rw [roundsFrom_succ 23 (by decide), roundsFrom_24]; exact hv56')
    unfold frame at hpost'
    simpa only [sepConj_assoc] using hpost'
  | succ m ih =>
    intro k s L sp p t1 t2 t3 t4 lr v56 R target post hkn hL hpc hrun hsp hal hregs hv56 hpost
    obtain ⟨h5, h6, h18, h12, h21, h1, h17, h16, h22, h10, h14, h4, h2, h9, h24, h23, h20, h7, h3, h27, h26, h25, h28, h19⟩ := hregs
    subst hv56
    have hk : k < 24 := by omega
    rw [table_focus 0x204038#64 Ref.rc k (by simpa [Ref.rc] using hk)]
    unfold frame
    simp only [sepConj_assoc]
    refine round_step s sp p t1 t2 t3 t4 lr (Ref.rc.getD k 0#64) k (L.getD 0 0) (L.getD 1 0) (L.getD 2 0) (L.getD 3 0) (L.getD 4 0) (L.getD 5 0) (L.getD 6 0) (L.getD 7 0) (L.getD 8 0) (L.getD 9 0) (L.getD 10 0) (L.getD 11 0) (L.getD 12 0) (L.getD 13 0) (L.getD 14 0) (L.getD 15 0) (L.getD 16 0) (L.getD 17 0) (L.getD 18 0) (L.getD 19 0) (L.getD 20 0) (L.getD 21 0) (L.getD 22 0) (L.getD 23 0) (L.getD 24 0) _ target post
      hpc hrun hsp hal h5 h6 h18 h12 h21 h1 h17 h16 h22 h10 h14 h4 h2 h9 h24 h23 h20 h7 h3 h27 h26 h25 h28 h19 ?_
    intro s' t1' t2' t3' t4' v56' hv56' hpc' hrun' hal' hsp' hfp' hvr' g5 g6 g18 g12 g21 g1 g17 g16 g22 g10 g14 g4 g2 g9 g24 g23 g20 g7 g3 g27 g26 g25 g28 g19 
    simp only [round_norm] at g5 g6 g18 g12 g21 g1 g17 g16 g22 g10 g14 g4 g2 g9 g24 g23 g20 g7 g3 g27 g26 g25 g28 g19 hv56'
    have hrefold : ((0x204038#64 + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ Ref.rc.getD k 0#64) ∗
        (pointsToArray 8 (· ↦₆₄ᵣ ·) 0x204038#64 (Ref.rc.take k) ∗
         (pointsToArray 8 (· ↦₆₄ᵣ ·) (0x204038#64 + BitVec.ofNat 64 (8 * (k + 1))) (Ref.rc.drop (k + 1)) ∗ R)) =
        (0x204038#64 ↦₆₄ᵣ* Ref.rc) ∗ R := by
      rw [table_focus 0x204038#64 Ref.rc k (by simpa [Ref.rc] using hk)]; simp only [sepConj_assoc]
    rw [hrefold]
    have hk23 : k < 23 := by omega
    rw [counter_ne k hk23] at hpc'
    simp only [↓reduceIte] at hpc'
    rw [counter_succ]
    have := ih (k + 1) s' (Ref.round L (Ref.rc.getD k 0#64)) sp p t1' t2' t3' t4' lr v56' R target post
      (by omega) (round_length _ _) hpc' hrun' hsp' hal' ⟨g5, g6, g18, g12, g21, g1, g17, g16, g22, g10, g14, g4, g2, g9, g24, g23, g20, g7, g3, g27, g26, g25, g28, g19⟩ hv56'
      (fun s'' t1'' t2'' t3'' t4'' c'' v56'' h1 h2 h3 h4 h5 h6 h7 h8 =>
        hpost s'' t1'' t2'' t3'' t4'' c'' v56'' h1 h2 h3 h4 (h5.trans hfp') (h6.trans hvr')
          (by rw [roundsFrom_succ k hk]; exact h7) (by rw [roundsFrom_succ k hk]; exact h8))
    unfold frame at this
    simpa only [sepConj_assoc] using this
