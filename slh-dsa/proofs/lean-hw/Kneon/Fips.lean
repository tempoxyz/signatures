import Kneon.Rows
import Ksha3.Writes
import ProofCommon.KeccakLaneGeneric
open Aeneas Aeneas.Std Result
open Spec.Keccak
open ProofCommon.KeccakLaneGeneric
namespace slhdsa.Kneon
open Ksha3 (Rows written)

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
  extract_lets uxt5 uxt6 uxt7 uxt8 uxt14 uxt15 uxt16 uxt17 uxt23 uxt24 uxt25 uxt26
    uxt32 uxt33 uxt34 uxt35 uxt41 uxt42 uxt43 uxt44
    uxt47 uxt48 uxt49 uxt52 uxt53 uxt54 uxt56 uxt57 uxt58 uxt59 uxt60 uxt61 uxt62 uxt63 uxt64
    x uxt66 uxt67 x1 uxt69 uxt70 x2 uxt72 uxt73 x3 uxt75 uxt76 x4 uxt78 uxt79
    x5 uxt80 uxt81 x6 uxt82 uxt83 x7 uxt84 uxt85 x8 uxt86 uxt87 x9 uxt88 uxt89
    x10 uxt90 uxt91 x11 uxt92 uxt93 x12 uxt94 uxt95 x13 uxt96 uxt97 x14 uxt98 uxt99
    x15 uxt100 uxt101 x16 uxt102 uxt103 x17 uxt104 uxt105 x18 uxt106 uxt107 x19 uxt108 uxt109
    x20 uxt110 uxt111 x21 uxt112 uxt113 x22 uxt114 uxt115 x23 uxt116 uxt117 x24 uxt118 uxt119
    uxt123 uxt124 uxt128 uxt129 uxt133 uxt134 uxt137 uxt138 uxt141 uxt142
    uxt146 uxt147 uxt151 uxt152 uxt156 uxt157 uxt160 uxt161 uxt164 uxt165
    uxt169 uxt170 uxt174 uxt175 uxt179 uxt180 uxt183 uxt184 uxt187 uxt188
    uxt192 uxt193 uxt197 uxt198 uxt202 uxt203 uxt206 uxt207 uxt210 uxt211
    uxt215 uxt216 uxt220 uxt221 uxt225 uxt226 uxt229 uxt230 uxt233 uxt234 uxt236
  rw [written a uxt236 uxt124 uxt129 uxt134 uxt138 uxt142 uxt147 uxt152 uxt157 uxt161 uxt165
    uxt170 uxt175 uxt180 uxt184 uxt188 uxt193 uxt198 uxt203 uxt207 uxt211 uxt216 uxt221 uxt226
    uxt230 uxt234 i hi j]
  rw [getElem!_proj_list25 (fun r => r j) uxt124 uxt129 uxt134 uxt138 uxt142 uxt147 uxt152 uxt157
    uxt161 uxt165 uxt170 uxt175 uxt180 uxt184 uxt188 uxt193 uxt198 uxt203 uxt207 uxt211 uxt216
    uxt221 uxt226 uxt230 uxt234 i hi]
  have hc0 : uxt8 j = parity (lane a j) 0 := mk_parity_right 0 (lane_at a j 0) (lane_at a j 5) (lane_at a j 10) (lane_at a j 15) (lane_at a j 20)
  have hc1 : uxt17 j = parity (lane a j) 1 := mk_parity_right 1 (lane_at a j 1) (lane_at a j 6) (lane_at a j 11) (lane_at a j 16) (lane_at a j 21)
  have hc2 : uxt26 j = parity (lane a j) 2 := mk_parity_right 2 (lane_at a j 2) (lane_at a j 7) (lane_at a j 12) (lane_at a j 17) (lane_at a j 22)
  have hc3 : uxt35 j = parity (lane a j) 3 := mk_parity_right 3 (lane_at a j 3) (lane_at a j 8) (lane_at a j 13) (lane_at a j 18) (lane_at a j 23)
  have hc4 : uxt44 j = parity (lane a j) 4 := mk_parity_right 4 (lane_at a j 4) (lane_at a j 9) (lane_at a j 14) (lane_at a j 19) (lane_at a j 24)
  have hd0 : uxt49 j = delta (lane a j) 0 := mk_delta_shift 0 hc4 hc1
  have hd1 : uxt54 j = delta (lane a j) 1 := mk_delta_shift 1 hc0 hc2
  have hd2 : uxt58 j = delta (lane a j) 2 := mk_delta_shift 2 hc1 hc3
  have hd3 : uxt61 j = delta (lane a j) 3 := mk_delta_shift 3 hc2 hc4
  have hd4 : uxt64 j = delta (lane a j) 4 := mk_delta_shift 4 hc3 hc0
  have hb0  : uxt67 j  = rhoPi (lane a j) 0  := mk_rhoPi_shift 0  0  0  64 (lane_at a j 0)  hd0
  have hb1  : uxt70 j  = rhoPi (lane a j) 1  := mk_rhoPi_shift 1  6  44 20 (lane_at a j 6)  hd1
  have hb2  : uxt73 j  = rhoPi (lane a j) 2  := mk_rhoPi_shift 2  12 43 21 (lane_at a j 12) hd2
  have hb3  : uxt76 j  = rhoPi (lane a j) 3  := mk_rhoPi_shift 3  18 21 43 (lane_at a j 18) hd3
  have hb4  : uxt79 j  = rhoPi (lane a j) 4  := mk_rhoPi_shift 4  24 14 50 (lane_at a j 24) hd4
  have hb5  : uxt81 j  = rhoPi (lane a j) 5  := mk_rhoPi_shift 5  3  28 36 (lane_at a j 3)  hd3
  have hb6  : uxt83 j  = rhoPi (lane a j) 6  := mk_rhoPi_shift 6  9  20 44 (lane_at a j 9)  hd4
  have hb7  : uxt85 j  = rhoPi (lane a j) 7  := mk_rhoPi_shift 7  10 3  61 (lane_at a j 10) hd0
  have hb8  : uxt87 j  = rhoPi (lane a j) 8  := mk_rhoPi_shift 8  16 45 19 (lane_at a j 16) hd1
  have hb9  : uxt89 j  = rhoPi (lane a j) 9  := mk_rhoPi_shift 9  22 61 3  (lane_at a j 22) hd2
  have hb10 : uxt91 j  = rhoPi (lane a j) 10 := mk_rhoPi_shift 10 1  1  63 (lane_at a j 1)  hd1
  have hb11 : uxt93 j  = rhoPi (lane a j) 11 := mk_rhoPi_shift 11 7  6  58 (lane_at a j 7)  hd2
  have hb12 : uxt95 j  = rhoPi (lane a j) 12 := mk_rhoPi_shift 12 13 25 39 (lane_at a j 13) hd3
  have hb13 : uxt97 j  = rhoPi (lane a j) 13 := mk_rhoPi_shift 13 19 8  56 (lane_at a j 19) hd4
  have hb14 : uxt99 j  = rhoPi (lane a j) 14 := mk_rhoPi_shift 14 20 18 46 (lane_at a j 20) hd0
  have hb15 : uxt101 j = rhoPi (lane a j) 15 := mk_rhoPi_shift 15 4  27 37 (lane_at a j 4)  hd4
  have hb16 : uxt103 j = rhoPi (lane a j) 16 := mk_rhoPi_shift 16 5  36 28 (lane_at a j 5)  hd0
  have hb17 : uxt105 j = rhoPi (lane a j) 17 := mk_rhoPi_shift 17 11 10 54 (lane_at a j 11) hd1
  have hb18 : uxt107 j = rhoPi (lane a j) 18 := mk_rhoPi_shift 18 17 15 49 (lane_at a j 17) hd2
  have hb19 : uxt109 j = rhoPi (lane a j) 19 := mk_rhoPi_shift 19 23 56 8  (lane_at a j 23) hd3
  have hb20 : uxt111 j = rhoPi (lane a j) 20 := mk_rhoPi_shift 20 2  62 2  (lane_at a j 2)  hd2
  have hb21 : uxt113 j = rhoPi (lane a j) 21 := mk_rhoPi_shift 21 8  55 9  (lane_at a j 8)  hd3
  have hb22 : uxt115 j = rhoPi (lane a j) 22 := mk_rhoPi_shift 22 14 39 25 (lane_at a j 14) hd4
  have hb23 : uxt117 j = rhoPi (lane a j) 23 := mk_rhoPi_shift 23 15 41 23 (lane_at a j 15) hd0
  have hb24 : uxt119 j = rhoPi (lane a j) 24 := mk_rhoPi_shift 24 21 2  62 (lane_at a j 21) hd1
  exact round_at_of_chiOp_ite (lane a j) rc.bv (fun a b c => a ^^^ (c &&& ~~~b)) chi_comm
    (uxt67 j) (uxt70 j) (uxt73 j) (uxt76 j) (uxt79 j)
    (uxt81 j) (uxt83 j) (uxt85 j) (uxt87 j) (uxt89 j)
    (uxt91 j) (uxt93 j) (uxt95 j) (uxt97 j) (uxt99 j)
    (uxt101 j) (uxt103 j) (uxt105 j) (uxt107 j) (uxt109 j)
    (uxt111 j) (uxt113 j) (uxt115 j) (uxt117 j) (uxt119 j)
    hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 i hi
end slhdsa.Kneon
