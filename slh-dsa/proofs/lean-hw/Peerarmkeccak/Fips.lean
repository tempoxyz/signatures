import Peerarmkeccak.Round
import ProofCommon.KeccakLaneGeneric
open Aeneas Aeneas.Std Result Spec.Keccak ProofCommon.KeccakLaneGeneric
namespace PeerKeccak.Arm
open slhdsa.Ksha3 (Reg Rows lane)

private theorem lane_at (a : Rows) (j : Fin 2) (k : Nat) (hk : k < 25 := by decide) :
    a.val[k]! j = (lane a j)[k]! :=
  ofFn25_eq (fun i => a.val[i.val]! j) k hk

private theorem theta_spec (a : Rows) (j : Fin 2) :
    let d := pure_theta a
    d.1 j = delta (lane a j) 0 ∧
    d.2.1 j = delta (lane a j) 1 ∧
    d.2.2.1 j = delta (lane a j) 2 ∧
    d.2.2.2.1 j = delta (lane a j) 3 ∧
    d.2.2.2.2 j = delta (lane a j) 4 := by
  unfold pure_theta
  extract_lets uxt uxt1 uxt2 uxt3 uxt4 uxt5 c0
    uxt6 uxt7 uxt8 uxt9 uxt10 uxt11 c1
    uxt12 uxt13 uxt14 uxt15 uxt16 uxt17 c2
    uxt18 uxt19 uxt20 uxt21 uxt22 uxt23 c3
    uxt24 uxt25 uxt26 uxt27 uxt28 uxt29 c4
    d0 d1 d2 d3 d4
  have hc0 : c0 j = parity (lane a j) 0 := mk_parity_split 0 (lane_at a j 0) (lane_at a j 5) (lane_at a j 10) (lane_at a j 15) (lane_at a j 20)
  have hc1 : c1 j = parity (lane a j) 1 := mk_parity_split 1 (lane_at a j 1) (lane_at a j 6) (lane_at a j 11) (lane_at a j 16) (lane_at a j 21)
  have hc2 : c2 j = parity (lane a j) 2 := mk_parity_split 2 (lane_at a j 2) (lane_at a j 7) (lane_at a j 12) (lane_at a j 17) (lane_at a j 22)
  have hc3 : c3 j = parity (lane a j) 3 := mk_parity_split 3 (lane_at a j 3) (lane_at a j 8) (lane_at a j 13) (lane_at a j 18) (lane_at a j 23)
  have hc4 : c4 j = parity (lane a j) 4 := mk_parity_split 4 (lane_at a j 4) (lane_at a j 9) (lane_at a j 14) (lane_at a j 19) (lane_at a j 24)
  exact ⟨mk_delta 0 hc4 hc1, mk_delta 1 hc0 hc2, mk_delta 2 hc1 hc3, mk_delta 3 hc2 hc4, mk_delta 4 hc3 hc0⟩

private theorem chi_iota_at (t : Rows) (rc : U64) (s : State) (j : Fin 2)
    (hb0  : t.val[0]! j  = rhoPi s 0)  (hb1  : t.val[6]! j  = rhoPi s 1)  (hb2  : t.val[12]! j = rhoPi s 2)  (hb3  : t.val[18]! j = rhoPi s 3)  (hb4  : t.val[24]! j = rhoPi s 4)
    (hb5  : t.val[3]! j  = rhoPi s 5)  (hb6  : t.val[9]! j  = rhoPi s 6)  (hb7  : t.val[10]! j = rhoPi s 7)  (hb8  : t.val[16]! j = rhoPi s 8)  (hb9  : t.val[22]! j = rhoPi s 9)
    (hb10 : t.val[1]! j  = rhoPi s 10) (hb11 : t.val[7]! j  = rhoPi s 11) (hb12 : t.val[13]! j = rhoPi s 12) (hb13 : t.val[19]! j = rhoPi s 13) (hb14 : t.val[20]! j = rhoPi s 14)
    (hb15 : t.val[4]! j  = rhoPi s 15) (hb16 : t.val[5]! j  = rhoPi s 16) (hb17 : t.val[11]! j = rhoPi s 17) (hb18 : t.val[17]! j = rhoPi s 18) (hb19 : t.val[23]! j = rhoPi s 19)
    (hb20 : t.val[2]! j  = rhoPi s 20) (hb21 : t.val[8]! j  = rhoPi s 21) (hb22 : t.val[14]! j = rhoPi s 22) (hb23 : t.val[15]! j = rhoPi s 23) (hb24 : t.val[21]! j = rhoPi s 24)
    (i : Nat) (hi : i < 25) :
    (pure_chi_iota t rc).val[i]! j = (round s rc.bv)[i]! := by
  unfold pure_chi_iota
  extract_lets rc_v uxt uxt1 uxt2 v20 uxt3 v21 uxt4 v22 v23 v24
    uxt5 uxt6 uxt7 v17 uxt8 v18 uxt9 v19 v15 v16
    uxt10 uxt11 uxt12 v10 uxt13 v11 uxt14 v12 v13 v14
    uxt15 uxt16 uxt17 v7 uxt18 v8 uxt19 v9 v5 v6
    uxt20 uxt21 uxt22 v3 uxt23 v4 uxt24 v0 v1 v2 v0_iota
  rw [Array.make_val, getElem!_proj_list25 (fun r => r j) v0_iota v1 v2 v3 v4 v5 v6 v7 v8 v9
    v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 i hi]
  exact round_at_of_chiOp_list s rc.bv (fun a b c => a ^^^ (c &&& ~~~b)) chi_comm
    (t.val[0]! j) (t.val[6]! j) (t.val[12]! j) (t.val[18]! j) (t.val[24]! j)
    (t.val[3]! j) (t.val[9]! j) (t.val[10]! j) (t.val[16]! j) (t.val[22]! j)
    (t.val[1]! j) (t.val[7]! j) (t.val[13]! j) (t.val[19]! j) (t.val[20]! j)
    (t.val[4]! j) (t.val[5]! j) (t.val[11]! j) (t.val[17]! j) (t.val[23]! j)
    (t.val[2]! j) (t.val[8]! j) (t.val[14]! j) (t.val[15]! j) (t.val[21]! j)
    hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 i hi

theorem lanes_fips (a : Rows) (rc : U64) (j : Fin 2) :
    lane (pureRound a rc) j = round (lane a j) rc.bv := by
  apply ext25 _ _ (by simp [lane]) (by simp [round])
  intro i hi
  rw [show (lane (pureRound a rc) j)[i]! = (pureRound a rc).val[i]! j from ofFnAt _ _ hi]
  unfold pureRound
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := theta_spec a j
  set d := pure_theta a
  exact chi_iota_at (pure_rho_pi a d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) rc (lane a j) j
    (mk_rhoPi_zero  0  0     (lane_at a j 0)  hd0)
    (mk_rhoPi_right 1  6  20 (lane_at a j 6)  hd1)
    (mk_rhoPi_right 2  12 21 (lane_at a j 12) hd2)
    (mk_rhoPi_right 3  18 43 (lane_at a j 18) hd3)
    (mk_rhoPi_right 4  24 50 (lane_at a j 24) hd4)
    (mk_rhoPi_right 5  3  36 (lane_at a j 3)  hd3)
    (mk_rhoPi_right 6  9  44 (lane_at a j 9)  hd4)
    (mk_rhoPi_right 7  10 61 (lane_at a j 10) hd0)
    (mk_rhoPi_right 8  16 19 (lane_at a j 16) hd1)
    (mk_rhoPi_right 9  22 3  (lane_at a j 22) hd2)
    (mk_rhoPi_right 10 1  63 (lane_at a j 1)  hd1)
    (mk_rhoPi_right 11 7  58 (lane_at a j 7)  hd2)
    (mk_rhoPi_right 12 13 39 (lane_at a j 13) hd3)
    (mk_rhoPi_right 13 19 56 (lane_at a j 19) hd4)
    (mk_rhoPi_right 14 20 46 (lane_at a j 20) hd0)
    (mk_rhoPi_right 15 4  37 (lane_at a j 4)  hd4)
    (mk_rhoPi_right 16 5  28 (lane_at a j 5)  hd0)
    (mk_rhoPi_right 17 11 54 (lane_at a j 11) hd1)
    (mk_rhoPi_right 18 17 49 (lane_at a j 17) hd2)
    (mk_rhoPi_right 19 23 8  (lane_at a j 23) hd3)
    (mk_rhoPi_right 20 2  2  (lane_at a j 2)  hd2)
    (mk_rhoPi_right 21 8  9  (lane_at a j 8)  hd3)
    (mk_rhoPi_right 22 14 25 (lane_at a j 14) hd4)
    (mk_rhoPi_right 23 15 23 (lane_at a j 15) hd0)
    (mk_rhoPi_right 24 21 62 (lane_at a j 21) hd1)
    i hi
end PeerKeccak.Arm
