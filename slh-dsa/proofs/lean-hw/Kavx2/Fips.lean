import Kavx2.Operations
import ProofCommon.KeccakLaneGeneric
open Aeneas Aeneas.Std Result
open Spec.Keccak
open ProofCommon.KeccakLaneGeneric
namespace slhdsa.Kavx2
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Lane `j` of an eight-way register pair: lanes 0-3 live in `lo`, lanes 4-7 in `hi`. -/
def wide (v : V) (j : Fin 8) : Lane :=
  if h : j.val < 4 then v.lo ⟨j.val, h⟩ else v.hi ⟨j.val - 4, by omega⟩

def lane (a : Rows) (j : Fin 8) : State :=
  _root_.Array.ofFn (n := 25) (fun i => wide a.val[i.val]! j)

theorem rol_eq (L R : I32) (l : Nat) (x : Lane) (hL : L.bv.toNat = l) (hR : R.bv.toNat = 64 - l) (hl : l < 64) :
    Operations.rol L R x = x.rotateLeft l := by
  simp only [Operations.rol, hL, hR, BitVec.rotateLeft_def, Nat.mod_eq_of_lt hl]

private theorem lane_at_lo (a : Rows) (j : Fin 8) (hj : j.val < 4) (k : Nat) (hk : k < 25 := by decide) :
    (a.val[k]!).lo ⟨j.val, hj⟩ = (lane a j)[k]! := by
  rw [lane, ← ofFn25_eq (fun i => wide a.val[i.val]! j) k hk]
  simp [wide, hj]

private theorem lane_at_hi (a : Rows) (j : Fin 8) (hj : ¬ j.val < 4) (k : Nat) (hk : k < 25 := by decide) :
    (a.val[k]!).hi ⟨j.val - 4, by omega⟩ = (lane a j)[k]! := by
  rw [lane, ← ofFn25_eq (fun i => wide a.val[i.val]! j) k hk]
  simp [wide, hj]

private theorem wide_ite_lo (j : Fin 8) (hj : j.val < 4) (rc : U64) (v0 : V) (vs : List V) (idx : Nat) :
    wide (if idx = 0 then ⟨fun k => v0.lo k ^^^ rc.bv, fun k => v0.hi k ^^^ rc.bv⟩ else vs[idx]!) j =
    if idx = 0 then v0.lo ⟨j.val, hj⟩ ^^^ rc.bv else (vs[idx]!).lo ⟨j.val, hj⟩ := by
  split <;> simp [wide, hj]

private theorem wide_ite_hi (j : Fin 8) (hj : ¬ j.val < 4) (rc : U64) (v0 : V) (vs : List V) (idx : Nat) :
    wide (if idx = 0 then ⟨fun k => v0.lo k ^^^ rc.bv, fun k => v0.hi k ^^^ rc.bv⟩ else vs[idx]!) j =
    if idx = 0 then v0.hi ⟨j.val - 4, by omega⟩ ^^^ rc.bv else (vs[idx]!).hi ⟨j.val - 4, by omega⟩ := by
  split <;> simp [wide, hj]

private theorem mk_delta_rol {s : State} (x : Nat) {c1 c2 : Lane}
    (h1 : c1 = parity s ((x + 4) % 5)) (h2 : c2 = parity s ((x + 1) % 5)) :
    c1 ^^^ Operations.rol 1#i32 63#i32 c2 = delta s x := by
  rw [rol_eq 1#i32 63#i32 1 c2 (by decide) (by decide) (by decide)]
  exact mk_delta x h1 h2

private theorem mk_rhoPi_rol {s : State} (dst src l : Nat) (L R : I32) {v d : Lane}
    (hv : v = s[src]!) (hd : d = delta s (src % 5))
    (hL : L.bv.toNat = l := by decide) (hR : R.bv.toNat = 64 - l := by decide) (hl : l < 64 := by decide)
    (hsrc : (dst % 5 + 3 * (dst / 5)) % 5 + 5 * (dst % 5) = src := by decide)
    (hrot : rotations[src]! = l := by decide) :
    Operations.rol L R (v ^^^ d) = rhoPi s dst := by
  rw [rol_eq L R l _ hL hR hl]
  exact mk_rhoPi_left dst src l hv hd hsrc hrot

theorem lanes_fips (a : Rows) (rc : U64) (j : Fin 8) :
    lane (compactRound a rc) j = round (lane a j) rc.bv := by
  apply ext25 _ _ (by simp [lane]) (by simp [round])
  intro idx hidx
  rw [show (lane (compactRound a rc) j)[idx]! = wide (compactRound a rc).val[idx]! j from ofFnAt _ _ hidx]
  unfold compactRound
  dsimp (config := { zeta := false, zetaDelta := false }) only [Id.run, pure]
  extract_lets v v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
    v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
    v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35
    v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47
    v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59
    v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71
    v72 v73 v74 v75 v76 v77 v78 v79 v80 v81 v82 v83
    v84 v85 v86 v87 v88 v89 v90 v91 v92 v93 v94 v95
    v96 v97 v98 v99 v100 v101 v102 v103 v104 v105 v106 v107
    v108 v109 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119
    v120 v121 v122 v123 v124
  rw [written a rc v78 v80 v82 v83 v84 v88 v90 v92 v93 v94 v98 v100 v102 v103 v104 v108 v110 v112 v113 v114 v118 v120 v122 v123 v124 idx hidx]
  by_cases hj : j.val < 4
  · let j' : Fin 4 := ⟨j.val, hj⟩
    rw [wide_ite_lo j hj rc]
    rw [getElem!_proj_list25 (fun v : V => v.lo j')
      v78 v80 v82 v83 v84 v88 v90 v92 v93 v94 v98 v100 v102 v103 v104 v108 v110 v112 v113 v114 v118 v120 v122 v123 v124 idx hidx]
    have hc0 : v6.lo j' = parity (lane a j) 0 := mk_parity_right 0 (lane_at_lo a j hj 0) (lane_at_lo a j hj 5) (lane_at_lo a j hj 10) (lane_at_lo a j hj 15) (lane_at_lo a j hj 20)
    have hc1 : v13.lo j' = parity (lane a j) 1 := mk_parity_right 1 (lane_at_lo a j hj 1) (lane_at_lo a j hj 6) (lane_at_lo a j hj 11) (lane_at_lo a j hj 16) (lane_at_lo a j hj 21)
    have hc2 : v20.lo j' = parity (lane a j) 2 := mk_parity_right 2 (lane_at_lo a j hj 2) (lane_at_lo a j hj 7) (lane_at_lo a j hj 12) (lane_at_lo a j hj 17) (lane_at_lo a j hj 22)
    have hc3 : v27.lo j' = parity (lane a j) 3 := mk_parity_right 3 (lane_at_lo a j hj 3) (lane_at_lo a j hj 8) (lane_at_lo a j hj 13) (lane_at_lo a j hj 18) (lane_at_lo a j hj 23)
    have hc4 : v34.lo j' = parity (lane a j) 4 := mk_parity_right 4 (lane_at_lo a j hj 4) (lane_at_lo a j hj 9) (lane_at_lo a j hj 14) (lane_at_lo a j hj 19) (lane_at_lo a j hj 24)
    have hd0 : v37.lo j' = delta (lane a j) 0 := mk_delta_rol 0 hc4 hc1
    have hd1 : v40.lo j' = delta (lane a j) 1 := mk_delta_rol 1 hc0 hc2
    have hd2 : v42.lo j' = delta (lane a j) 2 := mk_delta_rol 2 hc1 hc3
    have hd3 : v43.lo j' = delta (lane a j) 3 := mk_delta_rol 3 hc2 hc4
    have hd4 : v44.lo j' = delta (lane a j) 4 := mk_delta_rol 4 hc3 hc0
    have hb0 : v46.lo j' = rhoPi (lane a j) 0 := mk_rhoPi_rol 0 0 0 0#i32 64#i32 (lane_at_lo a j hj 0) hd0
    have hb1 : v48.lo j' = rhoPi (lane a j) 1 := mk_rhoPi_rol 1 6 44 44#i32 20#i32 (lane_at_lo a j hj 6) hd1
    have hb2 : v50.lo j' = rhoPi (lane a j) 2 := mk_rhoPi_rol 2 12 43 43#i32 21#i32 (lane_at_lo a j hj 12) hd2
    have hb3 : v52.lo j' = rhoPi (lane a j) 3 := mk_rhoPi_rol 3 18 21 21#i32 43#i32 (lane_at_lo a j hj 18) hd3
    have hb4 : v54.lo j' = rhoPi (lane a j) 4 := mk_rhoPi_rol 4 24 14 14#i32 50#i32 (lane_at_lo a j hj 24) hd4
    have hb5 : v55.lo j' = rhoPi (lane a j) 5 := mk_rhoPi_rol 5 3 28 28#i32 36#i32 (lane_at_lo a j hj 3) hd3
    have hb6 : v56.lo j' = rhoPi (lane a j) 6 := mk_rhoPi_rol 6 9 20 20#i32 44#i32 (lane_at_lo a j hj 9) hd4
    have hb7 : v57.lo j' = rhoPi (lane a j) 7 := mk_rhoPi_rol 7 10 3 3#i32 61#i32 (lane_at_lo a j hj 10) hd0
    have hb8 : v58.lo j' = rhoPi (lane a j) 8 := mk_rhoPi_rol 8 16 45 45#i32 19#i32 (lane_at_lo a j hj 16) hd1
    have hb9 : v59.lo j' = rhoPi (lane a j) 9 := mk_rhoPi_rol 9 22 61 61#i32 3#i32 (lane_at_lo a j hj 22) hd2
    have hb10 : v60.lo j' = rhoPi (lane a j) 10 := mk_rhoPi_rol 10 1 1 1#i32 63#i32 (lane_at_lo a j hj 1) hd1
    have hb11 : v61.lo j' = rhoPi (lane a j) 11 := mk_rhoPi_rol 11 7 6 6#i32 58#i32 (lane_at_lo a j hj 7) hd2
    have hb12 : v62.lo j' = rhoPi (lane a j) 12 := mk_rhoPi_rol 12 13 25 25#i32 39#i32 (lane_at_lo a j hj 13) hd3
    have hb13 : v63.lo j' = rhoPi (lane a j) 13 := mk_rhoPi_rol 13 19 8 8#i32 56#i32 (lane_at_lo a j hj 19) hd4
    have hb14 : v64.lo j' = rhoPi (lane a j) 14 := mk_rhoPi_rol 14 20 18 18#i32 46#i32 (lane_at_lo a j hj 20) hd0
    have hb15 : v65.lo j' = rhoPi (lane a j) 15 := mk_rhoPi_rol 15 4 27 27#i32 37#i32 (lane_at_lo a j hj 4) hd4
    have hb16 : v66.lo j' = rhoPi (lane a j) 16 := mk_rhoPi_rol 16 5 36 36#i32 28#i32 (lane_at_lo a j hj 5) hd0
    have hb17 : v67.lo j' = rhoPi (lane a j) 17 := mk_rhoPi_rol 17 11 10 10#i32 54#i32 (lane_at_lo a j hj 11) hd1
    have hb18 : v68.lo j' = rhoPi (lane a j) 18 := mk_rhoPi_rol 18 17 15 15#i32 49#i32 (lane_at_lo a j hj 17) hd2
    have hb19 : v69.lo j' = rhoPi (lane a j) 19 := mk_rhoPi_rol 19 23 56 56#i32 8#i32 (lane_at_lo a j hj 23) hd3
    have hb20 : v70.lo j' = rhoPi (lane a j) 20 := mk_rhoPi_rol 20 2 62 62#i32 2#i32 (lane_at_lo a j hj 2) hd2
    have hb21 : v71.lo j' = rhoPi (lane a j) 21 := mk_rhoPi_rol 21 8 55 55#i32 9#i32 (lane_at_lo a j hj 8) hd3
    have hb22 : v72.lo j' = rhoPi (lane a j) 22 := mk_rhoPi_rol 22 14 39 39#i32 25#i32 (lane_at_lo a j hj 14) hd4
    have hb23 : v73.lo j' = rhoPi (lane a j) 23 := mk_rhoPi_rol 23 15 41 41#i32 23#i32 (lane_at_lo a j hj 15) hd0
    have hb24 : v74.lo j' = rhoPi (lane a j) 24 := mk_rhoPi_rol 24 21 2 2#i32 62#i32 (lane_at_lo a j hj 21) hd1
    exact round_at_of_chiOp_ite (lane a j) rc.bv (fun a b c => a ^^^ ((~~~b) &&& c)) (fun _ _ _ => rfl)
      (v46.lo j') (v48.lo j') (v50.lo j') (v52.lo j') (v54.lo j') (v55.lo j') (v56.lo j') (v57.lo j') (v58.lo j') (v59.lo j') (v60.lo j') (v61.lo j') (v62.lo j') (v63.lo j') (v64.lo j') (v65.lo j') (v66.lo j') (v67.lo j') (v68.lo j') (v69.lo j') (v70.lo j') (v71.lo j') (v72.lo j') (v73.lo j') (v74.lo j')
      hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 idx hidx
  · let j' : Fin 4 := ⟨j.val - 4, by omega⟩
    rw [wide_ite_hi j hj rc]
    rw [getElem!_proj_list25 (fun v : V => v.hi j')
      v78 v80 v82 v83 v84 v88 v90 v92 v93 v94 v98 v100 v102 v103 v104 v108 v110 v112 v113 v114 v118 v120 v122 v123 v124 idx hidx]
    have hc0 : v6.hi j' = parity (lane a j) 0 := mk_parity_right 0 (lane_at_hi a j hj 0) (lane_at_hi a j hj 5) (lane_at_hi a j hj 10) (lane_at_hi a j hj 15) (lane_at_hi a j hj 20)
    have hc1 : v13.hi j' = parity (lane a j) 1 := mk_parity_right 1 (lane_at_hi a j hj 1) (lane_at_hi a j hj 6) (lane_at_hi a j hj 11) (lane_at_hi a j hj 16) (lane_at_hi a j hj 21)
    have hc2 : v20.hi j' = parity (lane a j) 2 := mk_parity_right 2 (lane_at_hi a j hj 2) (lane_at_hi a j hj 7) (lane_at_hi a j hj 12) (lane_at_hi a j hj 17) (lane_at_hi a j hj 22)
    have hc3 : v27.hi j' = parity (lane a j) 3 := mk_parity_right 3 (lane_at_hi a j hj 3) (lane_at_hi a j hj 8) (lane_at_hi a j hj 13) (lane_at_hi a j hj 18) (lane_at_hi a j hj 23)
    have hc4 : v34.hi j' = parity (lane a j) 4 := mk_parity_right 4 (lane_at_hi a j hj 4) (lane_at_hi a j hj 9) (lane_at_hi a j hj 14) (lane_at_hi a j hj 19) (lane_at_hi a j hj 24)
    have hd0 : v37.hi j' = delta (lane a j) 0 := mk_delta_rol 0 hc4 hc1
    have hd1 : v40.hi j' = delta (lane a j) 1 := mk_delta_rol 1 hc0 hc2
    have hd2 : v42.hi j' = delta (lane a j) 2 := mk_delta_rol 2 hc1 hc3
    have hd3 : v43.hi j' = delta (lane a j) 3 := mk_delta_rol 3 hc2 hc4
    have hd4 : v44.hi j' = delta (lane a j) 4 := mk_delta_rol 4 hc3 hc0
    have hb0 : v46.hi j' = rhoPi (lane a j) 0 := mk_rhoPi_rol 0 0 0 0#i32 64#i32 (lane_at_hi a j hj 0) hd0
    have hb1 : v48.hi j' = rhoPi (lane a j) 1 := mk_rhoPi_rol 1 6 44 44#i32 20#i32 (lane_at_hi a j hj 6) hd1
    have hb2 : v50.hi j' = rhoPi (lane a j) 2 := mk_rhoPi_rol 2 12 43 43#i32 21#i32 (lane_at_hi a j hj 12) hd2
    have hb3 : v52.hi j' = rhoPi (lane a j) 3 := mk_rhoPi_rol 3 18 21 21#i32 43#i32 (lane_at_hi a j hj 18) hd3
    have hb4 : v54.hi j' = rhoPi (lane a j) 4 := mk_rhoPi_rol 4 24 14 14#i32 50#i32 (lane_at_hi a j hj 24) hd4
    have hb5 : v55.hi j' = rhoPi (lane a j) 5 := mk_rhoPi_rol 5 3 28 28#i32 36#i32 (lane_at_hi a j hj 3) hd3
    have hb6 : v56.hi j' = rhoPi (lane a j) 6 := mk_rhoPi_rol 6 9 20 20#i32 44#i32 (lane_at_hi a j hj 9) hd4
    have hb7 : v57.hi j' = rhoPi (lane a j) 7 := mk_rhoPi_rol 7 10 3 3#i32 61#i32 (lane_at_hi a j hj 10) hd0
    have hb8 : v58.hi j' = rhoPi (lane a j) 8 := mk_rhoPi_rol 8 16 45 45#i32 19#i32 (lane_at_hi a j hj 16) hd1
    have hb9 : v59.hi j' = rhoPi (lane a j) 9 := mk_rhoPi_rol 9 22 61 61#i32 3#i32 (lane_at_hi a j hj 22) hd2
    have hb10 : v60.hi j' = rhoPi (lane a j) 10 := mk_rhoPi_rol 10 1 1 1#i32 63#i32 (lane_at_hi a j hj 1) hd1
    have hb11 : v61.hi j' = rhoPi (lane a j) 11 := mk_rhoPi_rol 11 7 6 6#i32 58#i32 (lane_at_hi a j hj 7) hd2
    have hb12 : v62.hi j' = rhoPi (lane a j) 12 := mk_rhoPi_rol 12 13 25 25#i32 39#i32 (lane_at_hi a j hj 13) hd3
    have hb13 : v63.hi j' = rhoPi (lane a j) 13 := mk_rhoPi_rol 13 19 8 8#i32 56#i32 (lane_at_hi a j hj 19) hd4
    have hb14 : v64.hi j' = rhoPi (lane a j) 14 := mk_rhoPi_rol 14 20 18 18#i32 46#i32 (lane_at_hi a j hj 20) hd0
    have hb15 : v65.hi j' = rhoPi (lane a j) 15 := mk_rhoPi_rol 15 4 27 27#i32 37#i32 (lane_at_hi a j hj 4) hd4
    have hb16 : v66.hi j' = rhoPi (lane a j) 16 := mk_rhoPi_rol 16 5 36 36#i32 28#i32 (lane_at_hi a j hj 5) hd0
    have hb17 : v67.hi j' = rhoPi (lane a j) 17 := mk_rhoPi_rol 17 11 10 10#i32 54#i32 (lane_at_hi a j hj 11) hd1
    have hb18 : v68.hi j' = rhoPi (lane a j) 18 := mk_rhoPi_rol 18 17 15 15#i32 49#i32 (lane_at_hi a j hj 17) hd2
    have hb19 : v69.hi j' = rhoPi (lane a j) 19 := mk_rhoPi_rol 19 23 56 56#i32 8#i32 (lane_at_hi a j hj 23) hd3
    have hb20 : v70.hi j' = rhoPi (lane a j) 20 := mk_rhoPi_rol 20 2 62 62#i32 2#i32 (lane_at_hi a j hj 2) hd2
    have hb21 : v71.hi j' = rhoPi (lane a j) 21 := mk_rhoPi_rol 21 8 55 55#i32 9#i32 (lane_at_hi a j hj 8) hd3
    have hb22 : v72.hi j' = rhoPi (lane a j) 22 := mk_rhoPi_rol 22 14 39 39#i32 25#i32 (lane_at_hi a j hj 14) hd4
    have hb23 : v73.hi j' = rhoPi (lane a j) 23 := mk_rhoPi_rol 23 15 41 41#i32 23#i32 (lane_at_hi a j hj 15) hd0
    have hb24 : v74.hi j' = rhoPi (lane a j) 24 := mk_rhoPi_rol 24 21 2 2#i32 62#i32 (lane_at_hi a j hj 21) hd1
    exact round_at_of_chiOp_ite (lane a j) rc.bv (fun a b c => a ^^^ ((~~~b) &&& c)) (fun _ _ _ => rfl)
      (v46.hi j') (v48.hi j') (v50.hi j') (v52.hi j') (v54.hi j') (v55.hi j') (v56.hi j') (v57.hi j') (v58.hi j') (v59.hi j') (v60.hi j') (v61.hi j') (v62.hi j') (v63.hi j') (v64.hi j') (v65.hi j') (v66.hi j') (v67.hi j') (v68.hi j') (v69.hi j') (v70.hi j') (v71.hi j') (v72.hi j') (v73.hi j') (v74.hi j')
      hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 idx hidx
end slhdsa.Kavx2
