import Aeneas
import Spec.ShakeWords

/-!
# Generic Keccak-f[1600] lane refinement layer

Backend-agnostic lemmas shared across all multi-lane Keccak implementations
(`Kneon`, `Ksha3`, `Kavx`, `Kmixed`, `Peerarmkeccak`):

* 25-slot `Array.set` writeback characterization (`set25_val`, `set25_iota_getElem!`).
* Bit-level rotation and XOR-5 normalizers (`shiftRotate`, `rightAsLeft`, `rotateLeft_zero`,
  `chi_comm`).
* Staged `Spec.Keccak` constructors for parity, delta, rho-pi, and chi-iota
  (`mk_parity_right`, `mk_parity_split`, `mk_delta`, `mk_delta_shift`,
  `mk_rhoPi_left`, `mk_rhoPi_zero`, `mk_rhoPi_shift`, `mk_rhoPi_right`,
  `round_at_of_chiOp_ite`, `round_at_of_chiOp_list`).
-/

open Aeneas Aeneas.Std

namespace ProofCommon.KeccakLaneGeneric

open Spec.Keccak

/-! ## Generic 25-slot row writeback -/

private theorem list_set_zipIdx {α : Type u} (l vs : List α) (k : Nat)
    (h : l.length = k + vs.length) :
    (vs.zipIdx k).foldl (fun acc p => acc.set p.2 p.1) l = l.take k ++ vs := by
  induction vs generalizing l k with
  | nil =>
    simp only [List.zipIdx_nil, List.foldl_nil, List.append_nil]
    have hlen : l.length = k := by simpa using h
    exact (List.take_of_length_le (Nat.le_of_eq hlen)).symm
  | cons v vs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons]
    have hk : k < l.length := by simp at h; omega
    have hlen' : (l.set k v).length = (k + 1) + vs.length := by
      simp only [List.length_set]
      simp only [List.length_cons] at h
      omega
    rw [ih (l.set k v) (k + 1) hlen']
    rw [List.take_succ_eq_append_getElem (by simpa using hk)]
    rw [List.take_set_of_le (Nat.le_refl k)]
    rw [List.getElem_set_self (by simpa using hk)]
    simp

theorem set25_val {α : Type} (a : Array α 25#usize)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : α) :
    (((((((((((((((((((((((((a.set 0#usize v0).set 1#usize v1).set 2#usize v2).set 3#usize v3).set 4#usize v4).set 5#usize v5).set 6#usize v6).set 7#usize v7).set 8#usize v8).set 9#usize v9).set 10#usize v10).set 11#usize v11).set 12#usize v12).set 13#usize v13).set 14#usize v14).set 15#usize v15).set 16#usize v16).set 17#usize v17).set 18#usize v18).set 19#usize v19).set 20#usize v20).set 21#usize v21).set 22#usize v22).set 23#usize v23).set 24#usize v24).val =
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24] := by
  have h := list_set_zipIdx a.val
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24]
    0 (by simp)
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil,
    List.take_zero, List.nil_append] at h
  simp only [Array.set_val_eq]
  exact h

theorem set25_iota_getElem! {α : Type} [Inhabited α] (a : Array α 25#usize) (f : α → α)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : α)
    (i : Nat) :
    let a25 := (((((((((((((((((((((((((a.set 0#usize v0).set 1#usize v1).set 2#usize v2).set 3#usize v3).set 4#usize v4).set 5#usize v5).set 6#usize v6).set 7#usize v7).set 8#usize v8).set 9#usize v9).set 10#usize v10).set 11#usize v11).set 12#usize v12).set 13#usize v13).set 14#usize v14).set 15#usize v15).set 16#usize v16).set 17#usize v17).set 18#usize v18).set 19#usize v19).set 20#usize v20).set 21#usize v21).set 22#usize v22).set 23#usize v23).set 24#usize v24)
    (a25.set 0#usize (f a25.val[0]!)).val[i]! =
      if i = 0 then f v0
      else ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24] : List α)[i]! := by
  intro a25
  have hv : a25.val =
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24] :=
    set25_val a v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
  rw [Array.set_val_eq, hv]
  cases i with
  | zero => rfl
  | succ n => rfl

/-! ## Bit-level rotation and logic normalizers -/

theorem shiftRotate (x : Lane) (l r : Nat) (h : l < 64) (hr : r = 64 - l) :
    ((x <<< l) &&& (BitVec.allOnes 64 <<< l)) ||| (x >>> r) = x.rotateLeft l := by
  rw [← BitVec.shiftLeft_and_distrib, BitVec.and_allOnes]
  simp [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, hr]

theorem rotateLeft_zero (x : Lane) : x.rotateLeft 0 = x := by
  ext i hi
  simp [BitVec.getElem_rotateLeft]

private theorem rotateRight_eq_rotateLeft (x : Lane) (l r : Nat)
    (_hl : l < 64) (_hr : r ≤ 64) (sum : r + l = 64) :
    x.rotateRight r = x.rotateLeft l := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
  split <;> split <;> (congr 1; omega)

private theorem rotateRight_zero (x : Lane) : x.rotateRight 0 = x.rotateLeft 0 := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
  split <;> split <;> (congr 1; omega)

theorem rightAsLeft (x : Lane) (r : Nat) (hr : r < 64) :
    x.rotateRight r = x.rotateLeft ((64 - r) % 64) := by
  by_cases h : r = 0
  · subst r; exact rotateRight_zero x
  · rw [Nat.mod_eq_of_lt (by omega : 64 - r < 64)]
    exact rotateRight_eq_rotateLeft x _ _ (by omega) (by omega) (by omega)

theorem chi_comm (a b c : Lane) : a ^^^ (c &&& ~~~b) = a ^^^ ((~~~b) &&& c) := by
  rw [BitVec.and_comm]

/-! ## Staged Keccak round constructors (parity -> delta -> rhoPi -> chi/iota) -/

theorem mk_parity_right {s : State} (x : Nat) {a0 a1 a2 a3 a4 : Lane}
    (h0 : a0 = s[x]!) (h1 : a1 = s[x + 5]!) (h2 : a2 = s[x + 10]!)
    (h3 : a3 = s[x + 15]!) (h4 : a4 = s[x + 20]!) :
    a0 ^^^ (a1 ^^^ (a2 ^^^ (a3 ^^^ a4))) = parity s x := by
  rw [h0, h1, h2, h3, h4]
  unfold parity
  ac_rfl

theorem mk_parity_split {s : State} (x : Nat) {a0 a1 a2 a3 a4 : Lane}
    (h0 : a0 = s[x]!) (h1 : a1 = s[x + 5]!) (h2 : a2 = s[x + 10]!)
    (h3 : a3 = s[x + 15]!) (h4 : a4 = s[x + 20]!) :
    a0 ^^^ a1 ^^^ (a2 ^^^ a3 ^^^ a4) = parity s x := by
  rw [h0, h1, h2, h3, h4]
  unfold parity
  ac_rfl

theorem mk_delta {s : State} (x : Nat) {c1 c2 : Lane}
    (h1 : c1 = parity s ((x + 4) % 5)) (h2 : c2 = parity s ((x + 1) % 5)) :
    c1 ^^^ c2.rotateLeft 1 = delta s x := by
  rw [h1, h2]; rfl

theorem mk_delta_shift {s : State} (x : Nat) {c1 c2 : Lane}
    (h1 : c1 = parity s ((x + 4) % 5)) (h2 : c2 = parity s ((x + 1) % 5)) :
    c1 ^^^ (((c2 <<< 1) &&& (BitVec.allOnes 64 <<< 1)) ||| (c2 >>> 63)) = delta s x := by
  rw [shiftRotate _ 1 63 (by decide) rfl, h1, h2]; rfl

theorem mk_rhoPi_left {s : State} (dst src l : Nat) {v d : Lane}
    (hv : v = s[src]!) (hd : d = delta s (src % 5))
    (hsrc : (dst % 5 + 3 * (dst / 5)) % 5 + 5 * (dst % 5) = src := by decide)
    (hl : rotations[src]! = l := by decide) :
    (v ^^^ d).rotateLeft l = rhoPi s dst := by
  rw [hv, hd]
  simp only [rhoPi, hsrc, hl, theta]

theorem mk_rhoPi_zero {s : State} (dst src : Nat) {v d : Lane}
    (hv : v = s[src]!) (hd : d = delta s (src % 5))
    (hsrc : (dst % 5 + 3 * (dst / 5)) % 5 + 5 * (dst % 5) = src := by decide)
    (hl : rotations[src]! = 0 := by decide) :
    v ^^^ d = rhoPi s dst := by
  rw [← rotateLeft_zero (v ^^^ d)]
  exact mk_rhoPi_left dst src 0 hv hd hsrc hl

theorem mk_rhoPi_shift {s : State} (dst src l r : Nat) {v d : Lane}
    (hv : v = s[src]!) (hd : d = delta s (src % 5))
    (hsrc : (dst % 5 + 3 * (dst / 5)) % 5 + 5 * (dst % 5) = src := by decide)
    (hl : rotations[src]! = l := by decide)
    (hlt : l < 64 := by decide) (hlr : r = 64 - l := by decide) :
    (((v ^^^ d) <<< l) &&& (BitVec.allOnes 64 <<< l)) ||| ((v ^^^ d) >>> r) = rhoPi s dst := by
  rw [shiftRotate _ l r hlt hlr]
  exact mk_rhoPi_left dst src l hv hd hsrc hl

theorem mk_rhoPi_right {s : State} (dst src r : Nat) {v d : Lane}
    (hv : v = s[src]!) (hd : d = delta s (src % 5))
    (hsrc : (dst % 5 + 3 * (dst / 5)) % 5 + 5 * (dst % 5) = src := by decide)
    (hr : r < 64 := by decide)
    (hrot : rotations[src]! = (64 - r) % 64 := by decide) :
    (v ^^^ d).rotateRight r = rhoPi s dst := by
  rw [rightAsLeft _ r hr]
  exact mk_rhoPi_left dst src ((64 - r) % 64) hv hd hsrc hrot

theorem getElem!_proj_list25 {α : Type} [Inhabited α] (proj : α → Lane)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : α)
    (i : Nat) (hi : i < 25) :
    proj (([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24] : List α)[i]!) =
    ([proj v0, proj v1, proj v2, proj v3, proj v4, proj v5, proj v6, proj v7, proj v8, proj v9, proj v10, proj v11, proj v12, proj v13, proj v14, proj v15, proj v16, proj v17, proj v18, proj v19, proj v20, proj v21, proj v22, proj v23, proj v24] : List Lane)[i]! := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

theorem ofFn25_eq (f : Fin 25 → Lane) (k : Nat) (hk : k < 25 := by decide) :
    f ⟨k, hk⟩ = (_root_.Array.ofFn (n := 25) f)[k]! :=
  (ofFnAt f k hk).symm

/-! ## Generic Chi + Iota round closure -/

theorem round_at_of_chiOp_ite (s : State) (rc : Lane)
    (chiOp : Lane → Lane → Lane → Lane)
    (hchi : ∀ a b c, chiOp a b c = a ^^^ ((~~~b) &&& c))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 : Lane)
    (h0 : b0 = rhoPi s 0) (h1 : b1 = rhoPi s 1) (h2 : b2 = rhoPi s 2) (h3 : b3 = rhoPi s 3) (h4 : b4 = rhoPi s 4)
    (h5 : b5 = rhoPi s 5) (h6 : b6 = rhoPi s 6) (h7 : b7 = rhoPi s 7) (h8 : b8 = rhoPi s 8) (h9 : b9 = rhoPi s 9)
    (h10 : b10 = rhoPi s 10) (h11 : b11 = rhoPi s 11) (h12 : b12 = rhoPi s 12) (h13 : b13 = rhoPi s 13) (h14 : b14 = rhoPi s 14)
    (h15 : b15 = rhoPi s 15) (h16 : b16 = rhoPi s 16) (h17 : b17 = rhoPi s 17) (h18 : b18 = rhoPi s 18) (h19 : b19 = rhoPi s 19)
    (h20 : b20 = rhoPi s 20) (h21 : b21 = rhoPi s 21) (h22 : b22 = rhoPi s 22) (h23 : b23 = rhoPi s 23) (h24 : b24 = rhoPi s 24)
    (i : Nat) (hi : i < 25) :
    (if i = 0 then chiOp b0 b1 b2 ^^^ rc
     else ([
       chiOp b0 b1 b2, chiOp b1 b2 b3, chiOp b2 b3 b4, chiOp b3 b4 b0, chiOp b4 b0 b1,
       chiOp b5 b6 b7, chiOp b6 b7 b8, chiOp b7 b8 b9, chiOp b8 b9 b5, chiOp b9 b5 b6,
       chiOp b10 b11 b12, chiOp b11 b12 b13, chiOp b12 b13 b14, chiOp b13 b14 b10, chiOp b14 b10 b11,
       chiOp b15 b16 b17, chiOp b16 b17 b18, chiOp b17 b18 b19, chiOp b18 b19 b15, chiOp b19 b15 b16,
       chiOp b20 b21 b22, chiOp b21 b22 b23, chiOp b22 b23 b24, chiOp b23 b24 b20, chiOp b24 b20 b21
     ] : List Lane)[i]!) = (round s rc)[i]! := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  rw [roundAt s rc i hi]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · exact congrArg (· ^^^ rc) (hchi _ _ _)
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · exact hchi _ _ _
  · omega

theorem round_at_of_chiOp_list (s : State) (rc : Lane)
    (chiOp : Lane → Lane → Lane → Lane)
    (hchi : ∀ a b c, chiOp a b c = a ^^^ ((~~~b) &&& c))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 : Lane)
    (h0 : b0 = rhoPi s 0) (h1 : b1 = rhoPi s 1) (h2 : b2 = rhoPi s 2) (h3 : b3 = rhoPi s 3) (h4 : b4 = rhoPi s 4)
    (h5 : b5 = rhoPi s 5) (h6 : b6 = rhoPi s 6) (h7 : b7 = rhoPi s 7) (h8 : b8 = rhoPi s 8) (h9 : b9 = rhoPi s 9)
    (h10 : b10 = rhoPi s 10) (h11 : b11 = rhoPi s 11) (h12 : b12 = rhoPi s 12) (h13 : b13 = rhoPi s 13) (h14 : b14 = rhoPi s 14)
    (h15 : b15 = rhoPi s 15) (h16 : b16 = rhoPi s 16) (h17 : b17 = rhoPi s 17) (h18 : b18 = rhoPi s 18) (h19 : b19 = rhoPi s 19)
    (h20 : b20 = rhoPi s 20) (h21 : b21 = rhoPi s 21) (h22 : b22 = rhoPi s 22) (h23 : b23 = rhoPi s 23) (h24 : b24 = rhoPi s 24)
    (i : Nat) (hi : i < 25) :
    ([
      chiOp b0 b1 b2 ^^^ rc, chiOp b1 b2 b3, chiOp b2 b3 b4, chiOp b3 b4 b0, chiOp b4 b0 b1,
      chiOp b5 b6 b7, chiOp b6 b7 b8, chiOp b7 b8 b9, chiOp b8 b9 b5, chiOp b9 b5 b6,
      chiOp b10 b11 b12, chiOp b11 b12 b13, chiOp b12 b13 b14, chiOp b13 b14 b10, chiOp b14 b10 b11,
      chiOp b15 b16 b17, chiOp b16 b17 b18, chiOp b17 b18 b19, chiOp b18 b19 b15, chiOp b19 b15 b16,
      chiOp b20 b21 b22, chiOp b21 b22 b23, chiOp b22 b23 b24, chiOp b23 b24 b20, chiOp b24 b20 b21
    ] : List Lane)[i]! = (round s rc)[i]! := by
  have h := round_at_of_chiOp_ite s rc chiOp hchi
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 i hi
  cases i with
  | zero => exact h
  | succ n => exact h

end ProofCommon.KeccakLaneGeneric
