import Kmixed.Writes
import ProofCommon.KeccakLaneGeneric
open Aeneas Aeneas.Std Result
open Spec.Keccak
open ProofCommon.KeccakLaneGeneric
namespace slhdsa.Kmixed

def project (v : V) (j : Fin 3) : Lane :=
  if h : j.val < 2 then v.pair ⟨j.val, h⟩ else v.scalar.bv

def lane (a : Rows) (j : Fin 3) : State :=
  _root_.Array.ofFn (n := 25) (fun i => project a.val[i.val]! j)

private theorem lane_at_pair (a : Rows) (j : Fin 3) (hj : j.val < 2) (k : Nat) (hk : k < 25 := by decide) :
    (a.val[k]!).pair ⟨j.val, hj⟩ = (lane a j)[k]! := by
  rw [lane, ← ofFn25_eq (fun i => project a.val[i.val]! j) k hk]
  simp [project, hj]

private theorem lane_at_scalar (a : Rows) (j : Fin 3) (hj : ¬ j.val < 2) (k : Nat) (hk : k < 25 := by decide) :
    (a.val[k]!).scalar.bv = (lane a j)[k]! := by
  rw [lane, ← ofFn25_eq (fun i => project a.val[i.val]! j) k hk]
  simp [project, hj]

private theorem project_ite_pair (j : Fin 3) (hj : j.val < 2) (rc : U64) (v0 : V) (vs : List V) (idx : Nat) :
    project (if idx = 0 then ⟨fun k => v0.pair k ^^^ rc.bv, v0.scalar ^^^ rc⟩ else vs[idx]!) j =
    if idx = 0 then v0.pair ⟨j.val, hj⟩ ^^^ rc.bv else (vs[idx]!).pair ⟨j.val, hj⟩ := by
  split <;> simp [project, hj]

private theorem project_ite_scalar (j : Fin 3) (hj : ¬ j.val < 2) (rc : U64) (v0 : V) (vs : List V) (idx : Nat) :
    project (if idx = 0 then ⟨fun k => v0.pair k ^^^ rc.bv, v0.scalar ^^^ rc⟩ else vs[idx]!) j =
    if idx = 0 then v0.scalar.bv ^^^ rc.bv else (vs[idx]!).scalar.bv := by
  split <;> simp [project, hj]

theorem lanes_fips (a : Rows) (rc : U64) (j : Fin 3) :
    lane (pureRound a rc) j = round (lane a j) rc.bv := by
  apply ext25 _ _ (by simp [lane]) (by simp [round])
  intro idx hidx
  rw [show (lane (pureRound a rc) j)[idx]! = project (pureRound a rc).val[idx]! j from ofFnAt _ _ hidx]
  unfold pureRound
  dsimp (config := { zeta := false, zetaDelta := false }) only [Id.run, pure]
  extract_lets uxt uxt1 i i1 uxt2 uxt3 i2 i3
    uxt4 uxt5 i4 i5 uxt6 uxt7 i6 i7
    uxt8 uxt9 i8 i9 uxt10 uxt11 i10 i11
    uxt12 uxt13 i12 i13 uxt14 uxt15 i14 i15
    uxt16 uxt17 i16 i17 uxt18 uxt19 i18 i19
    uxt20 uxt21 uxt22 i20 i21 uxt23 uxt24 uxt25 i22 i23
    uxt26 uxt27 uxt28 i24 i25 uxt29 uxt30 uxt31 i26 i27 uxt32 uxt33 uxt34 i28 i29
    x uxt35 uxt36 i30 i31 x1 uxt37 uxt38 i32 i33 x2 uxt39 uxt40 i34 i35 x3 uxt41 uxt42 i36 i37 x4 uxt43 uxt44 i38 i39
    x5 uxt45 uxt46 i40 i41 x6 uxt47 uxt48 i42 i43 x7 uxt49 uxt50 i44 i45 x8 uxt51 uxt52 i46 i47 x9 uxt53 uxt54 i48 i49
    x10 uxt55 uxt56 i50 i51 x11 uxt57 uxt58 i52 i53 x12 uxt59 uxt60 i54 i55 x13 uxt61 uxt62 i56 i57 x14 uxt63 uxt64 i58 i59
    x15 uxt65 uxt66 i60 i61 x16 uxt67 uxt68 i62 i63 x17 uxt69 uxt70 i64 i65 x18 uxt71 uxt72 i66 i67 x19 uxt73 uxt74 i68 i69
    x20 uxt75 uxt76 i70 i71 x21 uxt77 uxt78 i72 i73 x22 uxt79 uxt80 i74 i75 x23 uxt81 uxt82 i76 i77 x24 uxt83 uxt84 i78 i79
    uxt85 uxt86 i82 i83 i84 uxt87 uxt88 i86 i87 i88 uxt89 uxt90 i90 i91 i92 uxt91 uxt92 i93 i94 i95 uxt93 uxt94 i96 i97 i98
    uxt95 uxt96 i101 i102 i103 uxt97 uxt98 i105 i106 i107 uxt99 uxt100 i109 i110 i111 uxt101 uxt102 i112 i113 i114 uxt103 uxt104 i115 i116 i117
    uxt105 uxt106 i120 i121 i122 uxt107 uxt108 i124 i125 i126 uxt109 uxt110 i128 i129 i130 uxt111 uxt112 i131 i132 i133 uxt113 uxt114 i134 i135 i136
    uxt115 uxt116 i139 i140 i141 uxt117 uxt118 i143 i144 i145 uxt119 uxt120 i147 i148 i149 uxt121 uxt122 i150 i151 i152 uxt123 uxt124 i153 i154 i155
    uxt125 uxt126 i158 i159 i160 uxt127 uxt128 i162 i163 i164 uxt129 uxt130 i166 i167 i168 uxt131 uxt132 i169 i170 i171 uxt133 uxt134 i172 i173 i174
  rw [written a rc ⟨uxt86, i84⟩ ⟨uxt88, i88⟩ ⟨uxt90, i92⟩ ⟨uxt92, i95⟩ ⟨uxt94, i98⟩
    ⟨uxt96, i103⟩ ⟨uxt98, i107⟩ ⟨uxt100, i111⟩ ⟨uxt102, i114⟩ ⟨uxt104, i117⟩
    ⟨uxt106, i122⟩ ⟨uxt108, i126⟩ ⟨uxt110, i130⟩ ⟨uxt112, i133⟩ ⟨uxt114, i136⟩
    ⟨uxt116, i141⟩ ⟨uxt118, i145⟩ ⟨uxt120, i149⟩ ⟨uxt122, i152⟩ ⟨uxt124, i155⟩
    ⟨uxt126, i160⟩ ⟨uxt128, i164⟩ ⟨uxt130, i168⟩ ⟨uxt132, i171⟩ ⟨uxt134, i174⟩ idx hidx]
  by_cases hj : j.val < 2
  · rw [project_ite_pair j hj]
    let j' : Fin 2 := ⟨j.val, hj⟩
    rw [getElem!_proj_list25 (fun v : V => v.pair j')
      ⟨uxt86, i84⟩ ⟨uxt88, i88⟩ ⟨uxt90, i92⟩ ⟨uxt92, i95⟩ ⟨uxt94, i98⟩
      ⟨uxt96, i103⟩ ⟨uxt98, i107⟩ ⟨uxt100, i111⟩ ⟨uxt102, i114⟩ ⟨uxt104, i117⟩
      ⟨uxt106, i122⟩ ⟨uxt108, i126⟩ ⟨uxt110, i130⟩ ⟨uxt112, i133⟩ ⟨uxt114, i136⟩
      ⟨uxt116, i141⟩ ⟨uxt118, i145⟩ ⟨uxt120, i149⟩ ⟨uxt122, i152⟩ ⟨uxt124, i155⟩
      ⟨uxt126, i160⟩ ⟨uxt128, i164⟩ ⟨uxt130, i168⟩ ⟨uxt132, i171⟩ ⟨uxt134, i174⟩ idx hidx]
    have hc0 : uxt3 j'  = parity (lane a j) 0 := mk_parity_right 0 (lane_at_pair a j hj 0) (lane_at_pair a j hj 5) (lane_at_pair a j hj 10) (lane_at_pair a j hj 15) (lane_at_pair a j hj 20)
    have hc1 : uxt7 j'  = parity (lane a j) 1 := mk_parity_right 1 (lane_at_pair a j hj 1) (lane_at_pair a j hj 6) (lane_at_pair a j hj 11) (lane_at_pair a j hj 16) (lane_at_pair a j hj 21)
    have hc2 : uxt11 j' = parity (lane a j) 2 := mk_parity_right 2 (lane_at_pair a j hj 2) (lane_at_pair a j hj 7) (lane_at_pair a j hj 12) (lane_at_pair a j hj 17) (lane_at_pair a j hj 22)
    have hc3 : uxt15 j' = parity (lane a j) 3 := mk_parity_right 3 (lane_at_pair a j hj 3) (lane_at_pair a j hj 8) (lane_at_pair a j hj 13) (lane_at_pair a j hj 18) (lane_at_pair a j hj 23)
    have hc4 : uxt19 j' = parity (lane a j) 4 := mk_parity_right 4 (lane_at_pair a j hj 4) (lane_at_pair a j hj 9) (lane_at_pair a j hj 14) (lane_at_pair a j hj 19) (lane_at_pair a j hj 24)
    have hd0 : uxt22 j' = delta (lane a j) 0 := mk_delta_shift 0 hc4 hc1
    have hd1 : uxt25 j' = delta (lane a j) 1 := mk_delta_shift 1 hc0 hc2
    have hd2 : uxt28 j' = delta (lane a j) 2 := mk_delta_shift 2 hc1 hc3
    have hd3 : uxt31 j' = delta (lane a j) 3 := mk_delta_shift 3 hc2 hc4
    have hd4 : uxt34 j' = delta (lane a j) 4 := mk_delta_shift 4 hc3 hc0
    have hb0  : uxt36 j' = rhoPi (lane a j) 0  := mk_rhoPi_shift 0  0  0  64 (lane_at_pair a j hj 0)  hd0
    have hb1  : uxt38 j' = rhoPi (lane a j) 1  := mk_rhoPi_shift 1  6  44 20 (lane_at_pair a j hj 6)  hd1
    have hb2  : uxt40 j' = rhoPi (lane a j) 2  := mk_rhoPi_shift 2  12 43 21 (lane_at_pair a j hj 12) hd2
    have hb3  : uxt42 j' = rhoPi (lane a j) 3  := mk_rhoPi_shift 3  18 21 43 (lane_at_pair a j hj 18) hd3
    have hb4  : uxt44 j' = rhoPi (lane a j) 4  := mk_rhoPi_shift 4  24 14 50 (lane_at_pair a j hj 24) hd4
    have hb5  : uxt46 j' = rhoPi (lane a j) 5  := mk_rhoPi_shift 5  3  28 36 (lane_at_pair a j hj 3)  hd3
    have hb6  : uxt48 j' = rhoPi (lane a j) 6  := mk_rhoPi_shift 6  9  20 44 (lane_at_pair a j hj 9)  hd4
    have hb7  : uxt50 j' = rhoPi (lane a j) 7  := mk_rhoPi_shift 7  10 3  61 (lane_at_pair a j hj 10) hd0
    have hb8  : uxt52 j' = rhoPi (lane a j) 8  := mk_rhoPi_shift 8  16 45 19 (lane_at_pair a j hj 16) hd1
    have hb9  : uxt54 j' = rhoPi (lane a j) 9  := mk_rhoPi_shift 9  22 61 3  (lane_at_pair a j hj 22) hd2
    have hb10 : uxt56 j' = rhoPi (lane a j) 10 := mk_rhoPi_shift 10 1  1  63 (lane_at_pair a j hj 1)  hd1
    have hb11 : uxt58 j' = rhoPi (lane a j) 11 := mk_rhoPi_shift 11 7  6  58 (lane_at_pair a j hj 7)  hd2
    have hb12 : uxt60 j' = rhoPi (lane a j) 12 := mk_rhoPi_shift 12 13 25 39 (lane_at_pair a j hj 13) hd3
    have hb13 : uxt62 j' = rhoPi (lane a j) 13 := mk_rhoPi_shift 13 19 8  56 (lane_at_pair a j hj 19) hd4
    have hb14 : uxt64 j' = rhoPi (lane a j) 14 := mk_rhoPi_shift 14 20 18 46 (lane_at_pair a j hj 20) hd0
    have hb15 : uxt66 j' = rhoPi (lane a j) 15 := mk_rhoPi_shift 15 4  27 37 (lane_at_pair a j hj 4)  hd4
    have hb16 : uxt68 j' = rhoPi (lane a j) 16 := mk_rhoPi_shift 16 5  36 28 (lane_at_pair a j hj 5)  hd0
    have hb17 : uxt70 j' = rhoPi (lane a j) 17 := mk_rhoPi_shift 17 11 10 54 (lane_at_pair a j hj 11) hd1
    have hb18 : uxt72 j' = rhoPi (lane a j) 18 := mk_rhoPi_shift 18 17 15 49 (lane_at_pair a j hj 17) hd2
    have hb19 : uxt74 j' = rhoPi (lane a j) 19 := mk_rhoPi_shift 19 23 56 8  (lane_at_pair a j hj 23) hd3
    have hb20 : uxt76 j' = rhoPi (lane a j) 20 := mk_rhoPi_shift 20 2  62 2  (lane_at_pair a j hj 2)  hd2
    have hb21 : uxt78 j' = rhoPi (lane a j) 21 := mk_rhoPi_shift 21 8  55 9  (lane_at_pair a j hj 8)  hd3
    have hb22 : uxt80 j' = rhoPi (lane a j) 22 := mk_rhoPi_shift 22 14 39 25 (lane_at_pair a j hj 14) hd4
    have hb23 : uxt82 j' = rhoPi (lane a j) 23 := mk_rhoPi_shift 23 15 41 23 (lane_at_pair a j hj 15) hd0
    have hb24 : uxt84 j' = rhoPi (lane a j) 24 := mk_rhoPi_shift 24 21 2  62 (lane_at_pair a j hj 21) hd1
    exact round_at_of_chiOp_ite (lane a j) rc.bv (fun a b c => a ^^^ (c &&& ~~~b)) chi_comm
      (uxt36 j') (uxt38 j') (uxt40 j') (uxt42 j') (uxt44 j')
      (uxt46 j') (uxt48 j') (uxt50 j') (uxt52 j') (uxt54 j')
      (uxt56 j') (uxt58 j') (uxt60 j') (uxt62 j') (uxt64 j')
      (uxt66 j') (uxt68 j') (uxt70 j') (uxt72 j') (uxt74 j')
      (uxt76 j') (uxt78 j') (uxt80 j') (uxt82 j') (uxt84 j')
      hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 idx hidx
  · rw [project_ite_scalar j hj]
    rw [getElem!_proj_list25 (fun v : V => v.scalar.bv)
      ⟨uxt86, i84⟩ ⟨uxt88, i88⟩ ⟨uxt90, i92⟩ ⟨uxt92, i95⟩ ⟨uxt94, i98⟩
      ⟨uxt96, i103⟩ ⟨uxt98, i107⟩ ⟨uxt100, i111⟩ ⟨uxt102, i114⟩ ⟨uxt104, i117⟩
      ⟨uxt106, i122⟩ ⟨uxt108, i126⟩ ⟨uxt110, i130⟩ ⟨uxt112, i133⟩ ⟨uxt114, i136⟩
      ⟨uxt116, i141⟩ ⟨uxt118, i145⟩ ⟨uxt120, i149⟩ ⟨uxt122, i152⟩ ⟨uxt124, i155⟩
      ⟨uxt126, i160⟩ ⟨uxt128, i164⟩ ⟨uxt130, i168⟩ ⟨uxt132, i171⟩ ⟨uxt134, i174⟩ idx hidx]
    have hc0 : i3.bv  = parity (lane a j) 0 := mk_parity_split 0 (lane_at_scalar a j hj 0) (lane_at_scalar a j hj 5) (lane_at_scalar a j hj 10) (lane_at_scalar a j hj 15) (lane_at_scalar a j hj 20)
    have hc1 : i7.bv  = parity (lane a j) 1 := mk_parity_split 1 (lane_at_scalar a j hj 1) (lane_at_scalar a j hj 6) (lane_at_scalar a j hj 11) (lane_at_scalar a j hj 16) (lane_at_scalar a j hj 21)
    have hc2 : i11.bv = parity (lane a j) 2 := mk_parity_split 2 (lane_at_scalar a j hj 2) (lane_at_scalar a j hj 7) (lane_at_scalar a j hj 12) (lane_at_scalar a j hj 17) (lane_at_scalar a j hj 22)
    have hc3 : i15.bv = parity (lane a j) 3 := mk_parity_split 3 (lane_at_scalar a j hj 3) (lane_at_scalar a j hj 8) (lane_at_scalar a j hj 13) (lane_at_scalar a j hj 18) (lane_at_scalar a j hj 23)
    have hc4 : i19.bv = parity (lane a j) 4 := mk_parity_split 4 (lane_at_scalar a j hj 4) (lane_at_scalar a j hj 9) (lane_at_scalar a j hj 14) (lane_at_scalar a j hj 19) (lane_at_scalar a j hj 24)
    have hd0 : i21.bv = delta (lane a j) 0 := mk_delta 0 hc4 hc1
    have hd1 : i23.bv = delta (lane a j) 1 := mk_delta 1 hc0 hc2
    have hd2 : i25.bv = delta (lane a j) 2 := mk_delta 2 hc1 hc3
    have hd3 : i27.bv = delta (lane a j) 3 := mk_delta 3 hc2 hc4
    have hd4 : i29.bv = delta (lane a j) 4 := mk_delta 4 hc3 hc0
    have hb0  : i31.bv = rhoPi (lane a j) 0  := mk_rhoPi_left 0  0  0  (lane_at_scalar a j hj 0)  hd0
    have hb1  : i33.bv = rhoPi (lane a j) 1  := mk_rhoPi_left 1  6  44 (lane_at_scalar a j hj 6)  hd1
    have hb2  : i35.bv = rhoPi (lane a j) 2  := mk_rhoPi_left 2  12 43 (lane_at_scalar a j hj 12) hd2
    have hb3  : i37.bv = rhoPi (lane a j) 3  := mk_rhoPi_left 3  18 21 (lane_at_scalar a j hj 18) hd3
    have hb4  : i39.bv = rhoPi (lane a j) 4  := mk_rhoPi_left 4  24 14 (lane_at_scalar a j hj 24) hd4
    have hb5  : i41.bv = rhoPi (lane a j) 5  := mk_rhoPi_left 5  3  28 (lane_at_scalar a j hj 3)  hd3
    have hb6  : i43.bv = rhoPi (lane a j) 6  := mk_rhoPi_left 6  9  20 (lane_at_scalar a j hj 9)  hd4
    have hb7  : i45.bv = rhoPi (lane a j) 7  := mk_rhoPi_left 7  10 3  (lane_at_scalar a j hj 10) hd0
    have hb8  : i47.bv = rhoPi (lane a j) 8  := mk_rhoPi_left 8  16 45 (lane_at_scalar a j hj 16) hd1
    have hb9  : i49.bv = rhoPi (lane a j) 9  := mk_rhoPi_left 9  22 61 (lane_at_scalar a j hj 22) hd2
    have hb10 : i51.bv = rhoPi (lane a j) 10 := mk_rhoPi_left 10 1  1  (lane_at_scalar a j hj 1)  hd1
    have hb11 : i53.bv = rhoPi (lane a j) 11 := mk_rhoPi_left 11 7  6  (lane_at_scalar a j hj 7)  hd2
    have hb12 : i55.bv = rhoPi (lane a j) 12 := mk_rhoPi_left 12 13 25 (lane_at_scalar a j hj 13) hd3
    have hb13 : i57.bv = rhoPi (lane a j) 13 := mk_rhoPi_left 13 19 8  (lane_at_scalar a j hj 19) hd4
    have hb14 : i59.bv = rhoPi (lane a j) 14 := mk_rhoPi_left 14 20 18 (lane_at_scalar a j hj 20) hd0
    have hb15 : i61.bv = rhoPi (lane a j) 15 := mk_rhoPi_left 15 4  27 (lane_at_scalar a j hj 4)  hd4
    have hb16 : i63.bv = rhoPi (lane a j) 16 := mk_rhoPi_left 16 5  36 (lane_at_scalar a j hj 5)  hd0
    have hb17 : i65.bv = rhoPi (lane a j) 17 := mk_rhoPi_left 17 11 10 (lane_at_scalar a j hj 11) hd1
    have hb18 : i67.bv = rhoPi (lane a j) 18 := mk_rhoPi_left 18 17 15 (lane_at_scalar a j hj 17) hd2
    have hb19 : i69.bv = rhoPi (lane a j) 19 := mk_rhoPi_left 19 23 56 (lane_at_scalar a j hj 23) hd3
    have hb20 : i71.bv = rhoPi (lane a j) 20 := mk_rhoPi_left 20 2  62 (lane_at_scalar a j hj 2)  hd2
    have hb21 : i73.bv = rhoPi (lane a j) 21 := mk_rhoPi_left 21 8  55 (lane_at_scalar a j hj 8)  hd3
    have hb22 : i75.bv = rhoPi (lane a j) 22 := mk_rhoPi_left 22 14 39 (lane_at_scalar a j hj 14) hd4
    have hb23 : i77.bv = rhoPi (lane a j) 23 := mk_rhoPi_left 23 15 41 (lane_at_scalar a j hj 15) hd0
    have hb24 : i79.bv = rhoPi (lane a j) 24 := mk_rhoPi_left 24 21 2  (lane_at_scalar a j hj 21) hd1
    exact round_at_of_chiOp_ite (lane a j) rc.bv (fun a b c => a ^^^ ((~~~b) &&& c)) (fun _ _ _ => rfl)
      i31.bv i33.bv i35.bv i37.bv i39.bv
      i41.bv i43.bv i45.bv i47.bv i49.bv
      i51.bv i53.bv i55.bv i57.bv i59.bv
      i61.bv i63.bv i65.bv i67.bv i69.bv
      i71.bv i73.bv i75.bv i77.bv i79.bv
      hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 idx hidx
end slhdsa.Kmixed
