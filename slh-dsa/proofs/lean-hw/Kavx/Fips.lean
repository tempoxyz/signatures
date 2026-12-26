import Kavx.Writes
import Keccakasm.Proof
import ProofCommon.KeccakLaneGeneric
open Aeneas Aeneas.Std Result
open Spec.Keccak
open ProofCommon.KeccakLaneGeneric
namespace slhdsa.Kavx

def lane (a : Rows) (j : Fin 8) : State :=
  _root_.Array.ofFn (n := 25) (fun i => a.val[i.val]! j)

private theorem lane_at (a : Rows) (j : Fin 8) (k : Nat) (hk : k < 25 := by decide) :
    a.val[k]! j = (lane a j)[k]! :=
  ofFn25_eq (fun i => a.val[i.val]! j) k hk

private theorem mk_parity_xor3 {s : State} (x : Nat) {a0 a1 a2 a3 a4 : Lane}
    (h0 : a0 = s[x]!) (h1 : a1 = s[x + 5]!) (h2 : a2 = s[x + 10]!)
    (h3 : a3 = s[x + 15]!) (h4 : a4 = s[x + 20]!) :
    X86.ternary 150 a0 a1 (X86.ternary 150 a2 a3 a4) = parity s x := by
  rw [X86.xor3, X86.xor3]
  exact mk_parity_split x h0 h1 h2 h3 h4

theorem lanes_fips (a : Rows) (rc : U64) (j : Fin 8) :
    lane (pureRound a rc) j = round (lane a j) rc.bv := by
  apply ext25 _ _ (by simp [lane]) (by simp [round])
  intro i hi
  rw [show (lane (pureRound a rc) j)[i]! = (pureRound a rc).val[i]! j from ofFnAt _ _ hi]
  unfold pureRound
  dsimp (config := { zeta := false, zetaDelta := false }) only [Id.run, pure]
  extract_lets mi5 mi6 mi12 mi13 mi19 mi20 mi26 mi27 mi33 mi34
    mi37 mi38 mi41 mi42 mi44 mi45 mi46 mi47 mi48 mi49
    mi51 mi52 mi54 mi55 mi57 mi58 mi60 mi61 mi63 mi64
    mi65 mi66 mi67 mi68 mi69 mi70 mi71 mi72 mi73 mi74
    mi75 mi76 mi77 mi78 mi79 mi80 mi81 mi82 mi83 mi84
    mi85 mi86 mi87 mi88 mi89 mi90 mi91 mi92 mi93 mi94
    mi95 mi96 mi97 mi98 mi99 mi100 mi101 mi102 mi103 mi104
    mi108 mi112 mi116 mi119 mi122 mi126 mi130 mi134 mi137 mi140
    mi144 mi148 mi152 mi155 mi158 mi162 mi166 mi170 mi173 mi176
    mi180 mi184 mi188 mi191 mi194 mi196
  rw [written a mi196 mi108 mi112 mi116 mi119 mi122 mi126 mi130 mi134 mi137 mi140
    mi144 mi148 mi152 mi155 mi158 mi162 mi166 mi170 mi173 mi176 mi180 mi184 mi188
    mi191 mi194 i hi j]
  rw [getElem!_proj_list25 (fun r => r j) mi108 mi112 mi116 mi119 mi122 mi126 mi130 mi134 mi137 mi140
    mi144 mi148 mi152 mi155 mi158 mi162 mi166 mi170 mi173 mi176 mi180 mi184 mi188
    mi191 mi194 i hi]
  have hc0 : mi6 j  = parity (lane a j) 0 := mk_parity_xor3 0 (lane_at a j 0) (lane_at a j 5) (lane_at a j 10) (lane_at a j 15) (lane_at a j 20)
  have hc1 : mi13 j = parity (lane a j) 1 := mk_parity_xor3 1 (lane_at a j 1) (lane_at a j 6) (lane_at a j 11) (lane_at a j 16) (lane_at a j 21)
  have hc2 : mi20 j = parity (lane a j) 2 := mk_parity_xor3 2 (lane_at a j 2) (lane_at a j 7) (lane_at a j 12) (lane_at a j 17) (lane_at a j 22)
  have hc3 : mi27 j = parity (lane a j) 3 := mk_parity_xor3 3 (lane_at a j 3) (lane_at a j 8) (lane_at a j 13) (lane_at a j 18) (lane_at a j 23)
  have hc4 : mi34 j = parity (lane a j) 4 := mk_parity_xor3 4 (lane_at a j 4) (lane_at a j 9) (lane_at a j 14) (lane_at a j 19) (lane_at a j 24)
  have hd0 : mi38 j = delta (lane a j) 0 := mk_delta 0 hc4 hc1
  have hd1 : mi42 j = delta (lane a j) 1 := mk_delta 1 hc0 hc2
  have hd2 : mi45 j = delta (lane a j) 2 := mk_delta 2 hc1 hc3
  have hd3 : mi47 j = delta (lane a j) 3 := mk_delta 3 hc2 hc4
  have hd4 : mi49 j = delta (lane a j) 4 := mk_delta 4 hc3 hc0
  have hb0  : mi52 j  = rhoPi (lane a j) 0  := mk_rhoPi_left 0  0  0  (lane_at a j 0)  hd0
  have hb1  : mi55 j  = rhoPi (lane a j) 1  := mk_rhoPi_left 1  6  44 (lane_at a j 6)  hd1
  have hb2  : mi58 j  = rhoPi (lane a j) 2  := mk_rhoPi_left 2  12 43 (lane_at a j 12) hd2
  have hb3  : mi61 j  = rhoPi (lane a j) 3  := mk_rhoPi_left 3  18 21 (lane_at a j 18) hd3
  have hb4  : mi64 j  = rhoPi (lane a j) 4  := mk_rhoPi_left 4  24 14 (lane_at a j 24) hd4
  have hb5  : mi66 j  = rhoPi (lane a j) 5  := mk_rhoPi_left 5  3  28 (lane_at a j 3)  hd3
  have hb6  : mi68 j  = rhoPi (lane a j) 6  := mk_rhoPi_left 6  9  20 (lane_at a j 9)  hd4
  have hb7  : mi70 j  = rhoPi (lane a j) 7  := mk_rhoPi_left 7  10 3  (lane_at a j 10) hd0
  have hb8  : mi72 j  = rhoPi (lane a j) 8  := mk_rhoPi_left 8  16 45 (lane_at a j 16) hd1
  have hb9  : mi74 j  = rhoPi (lane a j) 9  := mk_rhoPi_left 9  22 61 (lane_at a j 22) hd2
  have hb10 : mi76 j  = rhoPi (lane a j) 10 := mk_rhoPi_left 10 1  1  (lane_at a j 1)  hd1
  have hb11 : mi78 j  = rhoPi (lane a j) 11 := mk_rhoPi_left 11 7  6  (lane_at a j 7)  hd2
  have hb12 : mi80 j  = rhoPi (lane a j) 12 := mk_rhoPi_left 12 13 25 (lane_at a j 13) hd3
  have hb13 : mi82 j  = rhoPi (lane a j) 13 := mk_rhoPi_left 13 19 8  (lane_at a j 19) hd4
  have hb14 : mi84 j  = rhoPi (lane a j) 14 := mk_rhoPi_left 14 20 18 (lane_at a j 20) hd0
  have hb15 : mi86 j  = rhoPi (lane a j) 15 := mk_rhoPi_left 15 4  27 (lane_at a j 4)  hd4
  have hb16 : mi88 j  = rhoPi (lane a j) 16 := mk_rhoPi_left 16 5  36 (lane_at a j 5)  hd0
  have hb17 : mi90 j  = rhoPi (lane a j) 17 := mk_rhoPi_left 17 11 10 (lane_at a j 11) hd1
  have hb18 : mi92 j  = rhoPi (lane a j) 18 := mk_rhoPi_left 18 17 15 (lane_at a j 17) hd2
  have hb19 : mi94 j  = rhoPi (lane a j) 19 := mk_rhoPi_left 19 23 56 (lane_at a j 23) hd3
  have hb20 : mi96 j  = rhoPi (lane a j) 20 := mk_rhoPi_left 20 2  62 (lane_at a j 2)  hd2
  have hb21 : mi98 j  = rhoPi (lane a j) 21 := mk_rhoPi_left 21 8  55 (lane_at a j 8)  hd3
  have hb22 : mi100 j = rhoPi (lane a j) 22 := mk_rhoPi_left 22 14 39 (lane_at a j 14) hd4
  have hb23 : mi102 j = rhoPi (lane a j) 23 := mk_rhoPi_left 23 15 41 (lane_at a j 15) hd0
  have hb24 : mi104 j = rhoPi (lane a j) 24 := mk_rhoPi_left 24 21 2  (lane_at a j 21) hd1
  exact round_at_of_chiOp_ite (lane a j) rc.bv (X86.ternary 210) KeccakAsm.chiInstruction
    (mi52 j) (mi55 j) (mi58 j) (mi61 j) (mi64 j)
    (mi66 j) (mi68 j) (mi70 j) (mi72 j) (mi74 j)
    (mi76 j) (mi78 j) (mi80 j) (mi82 j) (mi84 j)
    (mi86 j) (mi88 j) (mi90 j) (mi92 j) (mi94 j)
    (mi96 j) (mi98 j) (mi100 j) (mi102 j) (mi104 j)
    hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 i hi
end slhdsa.Kavx
