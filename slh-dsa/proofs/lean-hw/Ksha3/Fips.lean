import Ksha3.Writes
import ProofCommon.KeccakLaneGeneric
open Aeneas Aeneas.Std Result
open Spec.Keccak
open ProofCommon.KeccakLaneGeneric
namespace slhdsa.Ksha3

def lane (a : Rows) (j : Fin 2) : State :=
  _root_.Array.ofFn (n := 25) (fun i => a.val[i.val]! j)

private theorem lane_at (a : Rows) (j : Fin 2) (k : Nat) (hk : k < 25 := by decide) :
    a.val[k]! j = (lane a j)[k]! :=
  ofFn25_eq (fun i => a.val[i.val]! j) k hk

theorem lanes_fips (a : Rows) (rc : U64) (j : Fin 2) :
    lane (pureRound a rc) j = round (lane a j) rc.bv := by
  apply ext25 _ _ (by simp [lane]) (by simp [round])
  intro i hi
  rw [show (lane (pureRound a rc) j)[i]! = (pureRound a rc).val[i]! j from ofFnAt _ _ hi]
  unfold pureRound
  dsimp (config := { zeta := false, zetaDelta := false }) only [Id.run, pure]
  extract_lets uxt5 uxt6 uxt12 uxt13 uxt19 uxt20 uxt26 uxt27 uxt33 uxt34
    uxt37 uxt40 uxt42 uxt43 uxt44
    uxt46 uxt48 uxt50 uxt52 uxt54 uxt55 uxt56 uxt57 uxt58 uxt59
    uxt60 uxt61 uxt62 uxt63 uxt64 uxt65 uxt66 uxt67 uxt68 uxt69
    uxt70 uxt71 uxt72 uxt73 uxt74
    uxt78 uxt82 uxt86 uxt89 uxt92 uxt96 uxt100 uxt104 uxt107 uxt110
    uxt114 uxt118 uxt122 uxt125 uxt128 uxt132 uxt136 uxt140 uxt143 uxt146
    uxt150 uxt154 uxt158 uxt161 uxt164 uxt166
  rw [written a uxt166 uxt78 uxt82 uxt86 uxt89 uxt92 uxt96 uxt100 uxt104 uxt107 uxt110
    uxt114 uxt118 uxt122 uxt125 uxt128 uxt132 uxt136 uxt140 uxt143 uxt146 uxt150 uxt154 uxt158
    uxt161 uxt164 i hi j]
  rw [getElem!_proj_list25 (fun r => r j) uxt78 uxt82 uxt86 uxt89 uxt92 uxt96 uxt100 uxt104 uxt107 uxt110
    uxt114 uxt118 uxt122 uxt125 uxt128 uxt132 uxt136 uxt140 uxt143 uxt146 uxt150 uxt154 uxt158
    uxt161 uxt164 i hi]
  have hc0 : uxt6 j  = parity (lane a j) 0 := mk_parity_split 0 (lane_at a j 0) (lane_at a j 5) (lane_at a j 10) (lane_at a j 15) (lane_at a j 20)
  have hc1 : uxt13 j = parity (lane a j) 1 := mk_parity_split 1 (lane_at a j 1) (lane_at a j 6) (lane_at a j 11) (lane_at a j 16) (lane_at a j 21)
  have hc2 : uxt20 j = parity (lane a j) 2 := mk_parity_split 2 (lane_at a j 2) (lane_at a j 7) (lane_at a j 12) (lane_at a j 17) (lane_at a j 22)
  have hc3 : uxt27 j = parity (lane a j) 3 := mk_parity_split 3 (lane_at a j 3) (lane_at a j 8) (lane_at a j 13) (lane_at a j 18) (lane_at a j 23)
  have hc4 : uxt34 j = parity (lane a j) 4 := mk_parity_split 4 (lane_at a j 4) (lane_at a j 9) (lane_at a j 14) (lane_at a j 19) (lane_at a j 24)
  have hd0 : uxt37 j = delta (lane a j) 0 := mk_delta 0 hc4 hc1
  have hd1 : uxt40 j = delta (lane a j) 1 := mk_delta 1 hc0 hc2
  have hd2 : uxt42 j = delta (lane a j) 2 := mk_delta 2 hc1 hc3
  have hd3 : uxt43 j = delta (lane a j) 3 := mk_delta 3 hc2 hc4
  have hd4 : uxt44 j = delta (lane a j) 4 := mk_delta 4 hc3 hc0
  have hb0  : uxt46 j = rhoPi (lane a j) 0  := mk_rhoPi_right 0  0  0  (lane_at a j 0)  hd0
  have hb1  : uxt48 j = rhoPi (lane a j) 1  := mk_rhoPi_right 1  6  20 (lane_at a j 6)  hd1
  have hb2  : uxt50 j = rhoPi (lane a j) 2  := mk_rhoPi_right 2  12 21 (lane_at a j 12) hd2
  have hb3  : uxt52 j = rhoPi (lane a j) 3  := mk_rhoPi_right 3  18 43 (lane_at a j 18) hd3
  have hb4  : uxt54 j = rhoPi (lane a j) 4  := mk_rhoPi_right 4  24 50 (lane_at a j 24) hd4
  have hb5  : uxt55 j = rhoPi (lane a j) 5  := mk_rhoPi_right 5  3  36 (lane_at a j 3)  hd3
  have hb6  : uxt56 j = rhoPi (lane a j) 6  := mk_rhoPi_right 6  9  44 (lane_at a j 9)  hd4
  have hb7  : uxt57 j = rhoPi (lane a j) 7  := mk_rhoPi_right 7  10 61 (lane_at a j 10) hd0
  have hb8  : uxt58 j = rhoPi (lane a j) 8  := mk_rhoPi_right 8  16 19 (lane_at a j 16) hd1
  have hb9  : uxt59 j = rhoPi (lane a j) 9  := mk_rhoPi_right 9  22 3  (lane_at a j 22) hd2
  have hb10 : uxt60 j = rhoPi (lane a j) 10 := mk_rhoPi_right 10 1  63 (lane_at a j 1)  hd1
  have hb11 : uxt61 j = rhoPi (lane a j) 11 := mk_rhoPi_right 11 7  58 (lane_at a j 7)  hd2
  have hb12 : uxt62 j = rhoPi (lane a j) 12 := mk_rhoPi_right 12 13 39 (lane_at a j 13) hd3
  have hb13 : uxt63 j = rhoPi (lane a j) 13 := mk_rhoPi_right 13 19 56 (lane_at a j 19) hd4
  have hb14 : uxt64 j = rhoPi (lane a j) 14 := mk_rhoPi_right 14 20 46 (lane_at a j 20) hd0
  have hb15 : uxt65 j = rhoPi (lane a j) 15 := mk_rhoPi_right 15 4  37 (lane_at a j 4)  hd4
  have hb16 : uxt66 j = rhoPi (lane a j) 16 := mk_rhoPi_right 16 5  28 (lane_at a j 5)  hd0
  have hb17 : uxt67 j = rhoPi (lane a j) 17 := mk_rhoPi_right 17 11 54 (lane_at a j 11) hd1
  have hb18 : uxt68 j = rhoPi (lane a j) 18 := mk_rhoPi_right 18 17 49 (lane_at a j 17) hd2
  have hb19 : uxt69 j = rhoPi (lane a j) 19 := mk_rhoPi_right 19 23 8  (lane_at a j 23) hd3
  have hb20 : uxt70 j = rhoPi (lane a j) 20 := mk_rhoPi_right 20 2  2  (lane_at a j 2)  hd2
  have hb21 : uxt71 j = rhoPi (lane a j) 21 := mk_rhoPi_right 21 8  9  (lane_at a j 8)  hd3
  have hb22 : uxt72 j = rhoPi (lane a j) 22 := mk_rhoPi_right 22 14 25 (lane_at a j 14) hd4
  have hb23 : uxt73 j = rhoPi (lane a j) 23 := mk_rhoPi_right 23 15 23 (lane_at a j 15) hd0
  have hb24 : uxt74 j = rhoPi (lane a j) 24 := mk_rhoPi_right 24 21 62 (lane_at a j 21) hd1
  exact round_at_of_chiOp_ite (lane a j) rc.bv (fun a b c => a ^^^ (c &&& ~~~b)) chi_comm
    (uxt46 j) (uxt48 j) (uxt50 j) (uxt52 j) (uxt54 j)
    (uxt55 j) (uxt56 j) (uxt57 j) (uxt58 j) (uxt59 j)
    (uxt60 j) (uxt61 j) (uxt62 j) (uxt63 j) (uxt64 j)
    (uxt65 j) (uxt66 j) (uxt67 j) (uxt68 j) (uxt69 j)
    (uxt70 j) (uxt71 j) (uxt72 j) (uxt73 j) (uxt74 j)
    hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 i hi
end slhdsa.Ksha3
