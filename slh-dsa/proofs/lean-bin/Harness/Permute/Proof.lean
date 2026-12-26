/-
`permute_ok`: `slhdsa::shake256::permute` at `0x22af0c` in the pinned harness ELF implements
Keccak-f[1600] (generated). Composes the prologue, the 24-round loop and the epilogue, and converts
between the contract's list and stack-frame assertions and the explicit cells the stepper uses.
-/
import Harness.Permute.Loop
import Harness.Permute.Prologue
import Harness.Permute.Epilogue
import KeccakBin.Proof
import KeccakBin.SpecLink
open Arm64 ProofLib KeccakBin KeccakBin.Rot KeccakBin.Round Harness.Permute.Code

namespace Harness.Permute.Proof

arm64_proof_prelude

/-- Contract for `permute(state: &mut [u64; 25])`, ghost `(p, L)`: `x0 = p` owns the 25 lanes `L`;
    the round-constant table at `rcBase` is read-only; the caller provides a 176-byte stack frame.
    Afterwards `p` holds `keccakF L`. -/
def permuteSpec : Spec (BitVec 64 × List (BitVec 64)) where
  pre := fun (p, L) s0 =>
    ⌜s0.readReg64 .x0 = p ∧ L.length = 25⌝ ∗
    (p ↦₆₄* L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 176
  post := fun (p, L) s0 _ =>
    (p ↦₆₄* Ref.keccakF L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 176

def PermuteOk : Prop := subroutine_ok permuteProg permuteBase permuteSpec

theorem etaFrame (ws : List (BitVec 64)) (hw : ws.length = 22) : [ws.getD 0 0, ws.getD 1 0, ws.getD 2 0, ws.getD 3 0, ws.getD 4 0, ws.getD 5 0, ws.getD 6 0, ws.getD 7 0, ws.getD 8 0, ws.getD 9 0, ws.getD 10 0, ws.getD 11 0, ws.getD 12 0, ws.getD 13 0, ws.getD 14 0, ws.getD 15 0, ws.getD 16 0, ws.getD 17 0, ws.getD 18 0, ws.getD 19 0, ws.getD 20 0, ws.getD 21 0] = ws := by
  apply List.ext_getElem (by simp [hw])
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
  · omega

theorem frame_eq (sp : BitVec 64) :
    stackFrameAt sp 176 = ∃∗ ws : List (BitVec 64), ⌜ws.length = 22⌝ ∗ ((sp - 176#64) ↦₆₄* ws) :=
  stackFrameAt_eq_exists_pointsToWords64 sp 22

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
theorem permute_ok : PermuteOk := by
  unfold PermuteOk
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p, L⟩ R s0 hpc hrun hpre hal
  simp only [permuteSpec, rcBase] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hL⟩, hm⟩ := hpre
  rw [frame_eq] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  rw [show ∀ A B C D : SepProp, ((A ∗ B ∗ (⌜ws.length = 22⌝ ∗ C)) ∗ D) =
      ⌜ws.length = 22⌝ ∗ ((A ∗ B ∗ C) ∗ D) from fun _ _ _ _ => by ac_rfl, satisfies_pure_sepConj] at hm
  obtain ⟨hws, hm⟩ := hm
  rw [← etaFrame ws hws] at hm
  rw [← KeccakBin.Loop.eta25 L hL] at hm ⊢
  generalize ws.getD 0 0 = w0, ws.getD 1 0 = w1, ws.getD 2 0 = w2, ws.getD 3 0 = w3, ws.getD 4 0 = w4, ws.getD 5 0 = w5, ws.getD 6 0 = w6, ws.getD 7 0 = w7, ws.getD 8 0 = w8, ws.getD 9 0 = w9, ws.getD 10 0 = w10, ws.getD 11 0 = w11, ws.getD 12 0 = w12, ws.getD 13 0 = w13, ws.getD 14 0 = w14, ws.getD 15 0 = w15, ws.getD 16 0 = w16, ws.getD 17 0 = w17, ws.getD 18 0 = w18, ws.getD 19 0 = w19, ws.getD 20 0 = w20, ws.getD 21 0 = w21 at hm
  generalize L.getD 0 0 = l0, L.getD 1 0 = l1, L.getD 2 0 = l2, L.getD 3 0 = l3, L.getD 4 0 = l4, L.getD 5 0 = l5, L.getD 6 0 = l6, L.getD 7 0 = l7, L.getD 8 0 = l8, L.getD 9 0 = l9, L.getD 10 0 = l10, L.getD 11 0 = l11, L.getD 12 0 = l12, L.getD 13 0 = l13, L.getD 14 0 = l14, L.getD 15 0 = l15, L.getD 16 0 = l16, L.getD 17 0 = l17, L.getD 18 0 = l18, L.getD 19 0 = l19, L.getD 20 0 = l20, L.getD 21 0 = l21, L.getD 22 0 = l22, L.getD 23 0 = l23, L.getD 24 0 = l24 at hm ⊢
  simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hm
  refine ⟨((s0.sp - 176#64) ↦₆₄ w0) ∗ (((s0.sp - 176#64) + 8#64) ↦₆₄ w1) ∗ (((s0.sp - 176#64) + 16#64) ↦₆₄ w2) ∗ (((s0.sp - 176#64) + 24#64) ↦₆₄ w3) ∗ (((s0.sp - 176#64) + 32#64) ↦₆₄ w4) ∗ (((s0.sp - 176#64) + 40#64) ↦₆₄ w5) ∗ (((s0.sp - 176#64) + 48#64) ↦₆₄ w6) ∗ (((s0.sp - 176#64) + 56#64) ↦₆₄ w7) ∗ (((s0.sp - 176#64) + 64#64) ↦₆₄ w8) ∗ (((s0.sp - 176#64) + 72#64) ↦₆₄ w9) ∗ (((s0.sp - 176#64) + 80#64) ↦₆₄ w10) ∗ (((s0.sp - 176#64) + 88#64) ↦₆₄ w11) ∗ (((s0.sp - 176#64) + 96#64) ↦₆₄ w12) ∗ (((s0.sp - 176#64) + 104#64) ↦₆₄ w13) ∗ (((s0.sp - 176#64) + 112#64) ↦₆₄ w14) ∗ (((s0.sp - 176#64) + 120#64) ↦₆₄ w15) ∗ (((s0.sp - 176#64) + 128#64) ↦₆₄ w16) ∗ (((s0.sp - 176#64) + 136#64) ↦₆₄ w17) ∗ (((s0.sp - 176#64) + 144#64) ↦₆₄ w18) ∗ (((s0.sp - 176#64) + 152#64) ↦₆₄ w19) ∗ (((s0.sp - 176#64) + 160#64) ↦₆₄ w20) ∗ (((s0.sp - 176#64) + 168#64) ↦₆₄ w21) ∗ (p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3) ∗ ((p + 32#64) ↦₆₄ l4) ∗ ((p + 40#64) ↦₆₄ l5) ∗ ((p + 48#64) ↦₆₄ l6) ∗ ((p + 56#64) ↦₆₄ l7) ∗ ((p + 64#64) ↦₆₄ l8) ∗ ((p + 72#64) ↦₆₄ l9) ∗ ((p + 80#64) ↦₆₄ l10) ∗ ((p + 88#64) ↦₆₄ l11) ∗ ((p + 96#64) ↦₆₄ l12) ∗ ((p + 104#64) ↦₆₄ l13) ∗ ((p + 112#64) ↦₆₄ l14) ∗ ((p + 120#64) ↦₆₄ l15) ∗ ((p + 128#64) ↦₆₄ l16) ∗ ((p + 136#64) ↦₆₄ l17) ∗ ((p + 144#64) ↦₆₄ l18) ∗ ((p + 152#64) ↦₆₄ l19) ∗ ((p + 160#64) ↦₆₄ l20) ∗ ((p + 168#64) ↦₆₄ l21) ∗ ((p + 176#64) ↦₆₄ l22) ∗ ((p + 184#64) ↦₆₄ l23) ∗ ((p + 192#64) ↦₆₄ l24) ∗ (0x200a88#64 ↦₆₄ᵣ* Ref.rc),
    Satisfies.mono (sepConj_mono_left (Entails.of_eq (by ac_rfl))) hm, ?_⟩
  clear hm
  -- prologue
  refine Prologue.prologue s0 p (s0.sp - 176#64) l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21
    _ _ _ hpc hrun hal rfl hx0 ?_
  intro s1 v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 v152 v160 v168 eq0 eq8 eq16 eq24 eq32 eq40 eq48 eq56 eq64 eq72 eq80 eq88 eq96 eq104 eq112 eq120 eq128 eq136 eq144 eq152 eq160 eq168 hpc1 hrun1 hal1 hsp1 hvr1 h23 h11 h14 h30 h12 h4 h17 h2 h3 h24 h6 h18 h16 h5 h22 h20 h7 h15 h27 h26 h1 hcnt
  subst v0
  subst v8
  subst v16
  subst v24
  subst v32
  subst v40
  subst v80
  subst v88
  subst v96
  subst v104
  subst v112
  subst v120
  subst v128
  subst v136
  subst v144
  subst v152
  subst v160
  subst v168
  refine sepWP_of_pre_eq (P' := Loop.frame (s0.sp - 176#64) (w2) (w3) (w4) (w5) v48 v56 v64 v72 ∗ (0x200a88#64 ↦₆₄ᵣ* Ref.rc) ∗ (((s0.sp - 176#64) ↦₆₄ w0) ∗ (((s0.sp - 176#64) + 8#64) ↦₆₄ p) ∗ (((s0.sp - 176#64) + 80#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ (((s0.sp - 176#64) + 88#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ (((s0.sp - 176#64) + 96#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗ (((s0.sp - 176#64) + 104#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗ (((s0.sp - 176#64) + 112#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗ (((s0.sp - 176#64) + 120#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗ (((s0.sp - 176#64) + 128#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ (((s0.sp - 176#64) + 136#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ (((s0.sp - 176#64) + 144#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ (((s0.sp - 176#64) + 152#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ (((s0.sp - 176#64) + 160#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ (((s0.sp - 176#64) + 168#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ (p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3) ∗ ((p + 32#64) ↦₆₄ l4) ∗ ((p + 40#64) ↦₆₄ l5) ∗ ((p + 48#64) ↦₆₄ l6) ∗ ((p + 56#64) ↦₆₄ l7) ∗ ((p + 64#64) ↦₆₄ l8) ∗ ((p + 72#64) ↦₆₄ l9) ∗ ((p + 80#64) ↦₆₄ l10) ∗ ((p + 88#64) ↦₆₄ l11) ∗ ((p + 96#64) ↦₆₄ l12) ∗ ((p + 104#64) ↦₆₄ l13) ∗ ((p + 112#64) ↦₆₄ l14) ∗ ((p + 120#64) ↦₆₄ l15) ∗ ((p + 128#64) ↦₆₄ l16) ∗ ((p + 136#64) ↦₆₄ l17) ∗ ((p + 144#64) ↦₆₄ l18) ∗ ((p + 152#64) ↦₆₄ l19) ∗ ((p + 160#64) ↦₆₄ l20) ∗ ((p + 168#64) ↦₆₄ l21) ∗ ((p + 176#64) ↦₆₄ l22) ∗ ((p + 184#64) ↦₆₄ l23) ∗ ((p + 192#64) ↦₆₄ l24))) ?_ ?_
  · unfold Loop.frame; ac_rfl
  -- 24 rounds
  refine Loop.loop 23 0 s1 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] (s0.sp - 176#64) (w2) (w3) (w4) (w5) v48 v56 v64 v72 _ _ _ (by decide) rfl
    hpc1 hrun1 hsp1 hal1 ⟨h23, h11, h14, h30, h12, h4, h17, h2, h3, h24, h6, h18, h16, h5, h22, h20, h7, h15, h27, h26, h1⟩ hcnt eq48 eq56 eq64 eq72 ?_
  intro s2 t16' t24' t32' t40' v48' v56' v64' v72' hv48' hv56' hv64' hv72' hpc2 hrun2 hal2 hsp2 hvr2 hregs2
  obtain ⟨g23, g11, g14, g30, g12, g4, g17, g2, g3, g24, g6, g18, g16, g5, g22, g20, g7, g15, g27, g26, g1⟩ := hregs2
  subst v48'
  subst v56'
  subst v64'
  subst v72'
  -- epilogue
  refine sepWP_of_pre_eq (P' := ((s0.sp - 176#64) ↦₆₄ w0) ∗ (((s0.sp - 176#64) + 8#64) ↦₆₄ p) ∗ (((s0.sp - 176#64) + 16#64) ↦₆₄ t16') ∗ (((s0.sp - 176#64) + 24#64) ↦₆₄ t24') ∗ (((s0.sp - 176#64) + 32#64) ↦₆₄ t32') ∗ (((s0.sp - 176#64) + 40#64) ↦₆₄ t40') ∗ (((s0.sp - 176#64) + 48#64) ↦₆₄ (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 4 0) 0)) ∗ (((s0.sp - 176#64) + 56#64) ↦₆₄ (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 13 0) 0)) ∗ (((s0.sp - 176#64) + 64#64) ↦₆₄ (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 9 0) 0)) ∗ (((s0.sp - 176#64) + 72#64) ↦₆₄ (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 1 0) 0)) ∗ (((s0.sp - 176#64) + 80#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ (((s0.sp - 176#64) + 88#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ (((s0.sp - 176#64) + 96#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗ (((s0.sp - 176#64) + 104#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗ (((s0.sp - 176#64) + 112#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗ (((s0.sp - 176#64) + 120#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗ (((s0.sp - 176#64) + 128#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ (((s0.sp - 176#64) + 136#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ (((s0.sp - 176#64) + 144#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ (((s0.sp - 176#64) + 152#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ (((s0.sp - 176#64) + 160#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ (((s0.sp - 176#64) + 168#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ (p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3) ∗ ((p + 32#64) ↦₆₄ l4) ∗ ((p + 40#64) ↦₆₄ l5) ∗ ((p + 48#64) ↦₆₄ l6) ∗ ((p + 56#64) ↦₆₄ l7) ∗ ((p + 64#64) ↦₆₄ l8) ∗ ((p + 72#64) ↦₆₄ l9) ∗ ((p + 80#64) ↦₆₄ l10) ∗ ((p + 88#64) ↦₆₄ l11) ∗ ((p + 96#64) ↦₆₄ l12) ∗ ((p + 104#64) ↦₆₄ l13) ∗ ((p + 112#64) ↦₆₄ l14) ∗ ((p + 120#64) ↦₆₄ l15) ∗ ((p + 128#64) ↦₆₄ l16) ∗ ((p + 136#64) ↦₆₄ l17) ∗ ((p + 144#64) ↦₆₄ l18) ∗ ((p + 152#64) ↦₆₄ l19) ∗ ((p + 160#64) ↦₆₄ l20) ∗ ((p + 168#64) ↦₆₄ l21) ∗ ((p + 176#64) ↦₆₄ l22) ∗ ((p + 184#64) ↦₆₄ l23) ∗ ((p + 192#64) ↦₆₄ l24) ∗ (0x200a88#64 ↦₆₄ᵣ* Ref.rc)) ?_ ?_
  · unfold Loop.frame; ac_rfl
  refine Epilogue.epilogue s2 (s0.sp - 176#64) p ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 0 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 1 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 2 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 3 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 4 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 5 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 6 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 7 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 8 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 9 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 10 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 11 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 12 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 13 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 14 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 15 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 16 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 17 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 18 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 19 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 20 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 21 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 22 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 23 0) ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 24 0) l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 (w0) (t16') (t24') (t32') (t40') (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    _ _ _ hpc2 hrun2 hal2 hsp2 g23 g11 g14 g30 g12 g4 g17 g2 g3 g24 g6 g18 g16 g5 g22 g20 g7 g15 g27 g26 g1 ?_
  intro s3 hpc3 hrun3 hsp3 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hvr3
  refine SepWP.done hpc3 hrun3 ⟨?_, ?_, ?_⟩
  · intro hmf
    show s3.mem ⊨ ((p ↦₆₄* Ref.keccakF [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 176) ∗ R
    have hlen : (KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).length = 25 := KeccakBin.Proof.foldl_round_length _ _ rfl
    rw [frame_eq, KeccakBin.Proof.keccakF_eq_roundsFrom, ← KeccakBin.Loop.eta25 _ hlen]
    unfold rcBase
    refine Satisfies.mono (sepConj_mono_left ?_) hmf
    rw [sepExists_sepConj_right, sepExists_sepConj_right]
    refine Entails.sepExists_right [w0, p, t16', t24', t32', t40', (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 4 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 13 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 9 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 1 0) 0), s0.readReg64 (.gpr 29#5), s0.readReg64 (.gpr 30#5), s0.readReg64 (.gpr 28#5), s0.readReg64 (.gpr 27#5), s0.readReg64 (.gpr 26#5), s0.readReg64 (.gpr 25#5), s0.readReg64 (.gpr 24#5), s0.readReg64 (.gpr 23#5), s0.readReg64 (.gpr 22#5), s0.readReg64 (.gpr 21#5), s0.readReg64 (.gpr 20#5), s0.readReg64 (.gpr 19#5)] ?_
    rw [show ∀ A B C : SepProp, (A ∗ B ∗ (⌜[w0, p, t16', t24', t32', t40', (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 4 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 13 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 9 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 1 0) 0), s0.readReg64 (.gpr 29#5), s0.readReg64 (.gpr 30#5), s0.readReg64 (.gpr 28#5), s0.readReg64 (.gpr 27#5), s0.readReg64 (.gpr 26#5), s0.readReg64 (.gpr 25#5), s0.readReg64 (.gpr 24#5), s0.readReg64 (.gpr 23#5), s0.readReg64 (.gpr 22#5), s0.readReg64 (.gpr 21#5), s0.readReg64 (.gpr 20#5), s0.readReg64 (.gpr 19#5)].length = 22⌝ ∗ C)) =
      ⌜[w0, p, t16', t24', t32', t40', (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 4 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 13 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 9 0) 0), (rotl ((KeccakBin.Loop.roundsFrom 0 [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24]).getD 1 0) 0), s0.readReg64 (.gpr 29#5), s0.readReg64 (.gpr 30#5), s0.readReg64 (.gpr 28#5), s0.readReg64 (.gpr 27#5), s0.readReg64 (.gpr 26#5), s0.readReg64 (.gpr 25#5), s0.readReg64 (.gpr 24#5), s0.readReg64 (.gpr 23#5), s0.readReg64 (.gpr 22#5), s0.readReg64 (.gpr 21#5), s0.readReg64 (.gpr 20#5), s0.readReg64 (.gpr 19#5)].length = 22⌝ ∗ (A ∗ B ∗ C) from fun _ _ _ => by ac_rfl]
    refine Entails.pure_right rfl ?_
    simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
    exact Entails.of_eq (by ac_rfl)
  · rw [hsp3]; exact BitVec.sub_add_cancel _ _
  · exact ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, hvr3.trans (hvr2.trans hvr1)⟩

/-- The same statement about the repository's FIPS 202 reference. -/
theorem keccakF_spec (L : Ref.Lanes) (hL : L.length = 25) :
    Ref.keccakF L = (Spec.Keccak.permute L.toArray).toList := KeccakBin.SpecLink.keccakF_eq_spec L hL

end Harness.Permute.Proof
