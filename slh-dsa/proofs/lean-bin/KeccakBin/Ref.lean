/-
Keccak-f[1600] as written in FIPS 202 §3.2 (θ, ρ, π, χ, ι), on 25 lanes indexed x + 5*y.
This file is the specification side of the spike: it imports nothing from the ISA model.
-/

namespace KeccakBin.Ref

abbrev Lanes := List (BitVec 64)

/-- FIPS 202 round constants RC[0..23]. -/
def rc : List (BitVec 64) :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- ρ offsets r[x + 5*y] (FIPS 202 Table 2). -/
def rho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def lane (a : Lanes) (x y : Nat) : BitVec 64 := a.getD (x % 5 + 5 * (y % 5)) 0

def theta (a : Lanes) : Lanes :=
  let c (x : Nat) := lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d (x : Nat) := c (x + 4) ^^^ (c (x + 1)).rotateLeft 1
  List.ofFn (n := 25) fun i => a.getD i 0 ^^^ d (i.val % 5)

/-- ρ then π: B[y, 2x + 3y] = rot(A[x, y], r[x, y]). Output lane (x', y') takes input
    (x, y) = (x' + 3y', x'). -/
def rhoPi (a : Lanes) : Lanes :=
  List.ofFn (n := 25) fun i =>
    let x' := i.val % 5
    let y' := i.val / 5
    let x := (x' + 3 * y') % 5
    let y := x'
    (lane a x y).rotateLeft (rho.getD (x + 5 * y) 0)

def chi (a : Lanes) : Lanes :=
  List.ofFn (n := 25) fun i =>
    let x := i.val % 5
    let y := i.val / 5
    lane a x y ^^^ (~~~(lane a (x + 1) y) &&& lane a (x + 2) y)

def iota (a : Lanes) (r : BitVec 64) : Lanes :=
  List.ofFn (n := 25) fun i => if i.val = 0 then a.getD 0 0 ^^^ r else a.getD i 0

def round (a : Lanes) (r : BitVec 64) : Lanes :=
  iota (chi (rhoPi (theta a))) r

/-- `Ref.round` with every lane written out (θ, ρπ, χ, ι). `round_eq_roundX` proves it
    equal to `Ref.round` by unfolding. -/
def roundX (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) : Lanes :=
  let c0 := l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20
  let c1 := l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21
  let c2 := l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22
  let c3 := l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23
  let c4 := l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24
  let d0 := c4 ^^^ c1.rotateLeft 1
  let d1 := c0 ^^^ c2.rotateLeft 1
  let d2 := c1 ^^^ c3.rotateLeft 1
  let d3 := c2 ^^^ c4.rotateLeft 1
  let d4 := c3 ^^^ c0.rotateLeft 1
  let b0 := (l0 ^^^ d0).rotateLeft 0
  let b1 := (l6 ^^^ d1).rotateLeft 44
  let b2 := (l12 ^^^ d2).rotateLeft 43
  let b3 := (l18 ^^^ d3).rotateLeft 21
  let b4 := (l24 ^^^ d4).rotateLeft 14
  let b5 := (l3 ^^^ d3).rotateLeft 28
  let b6 := (l9 ^^^ d4).rotateLeft 20
  let b7 := (l10 ^^^ d0).rotateLeft 3
  let b8 := (l16 ^^^ d1).rotateLeft 45
  let b9 := (l22 ^^^ d2).rotateLeft 61
  let b10 := (l1 ^^^ d1).rotateLeft 1
  let b11 := (l7 ^^^ d2).rotateLeft 6
  let b12 := (l13 ^^^ d3).rotateLeft 25
  let b13 := (l19 ^^^ d4).rotateLeft 8
  let b14 := (l20 ^^^ d0).rotateLeft 18
  let b15 := (l4 ^^^ d4).rotateLeft 27
  let b16 := (l5 ^^^ d0).rotateLeft 36
  let b17 := (l11 ^^^ d1).rotateLeft 10
  let b18 := (l17 ^^^ d2).rotateLeft 15
  let b19 := (l23 ^^^ d3).rotateLeft 56
  let b20 := (l2 ^^^ d2).rotateLeft 62
  let b21 := (l8 ^^^ d3).rotateLeft 55
  let b22 := (l14 ^^^ d4).rotateLeft 39
  let b23 := (l15 ^^^ d0).rotateLeft 41
  let b24 := (l21 ^^^ d1).rotateLeft 2
  [(b0 ^^^ (~~~b1 &&& b2)) ^^^ r,
   b1 ^^^ (~~~b2 &&& b3),
   b2 ^^^ (~~~b3 &&& b4),
   b3 ^^^ (~~~b4 &&& b0),
   b4 ^^^ (~~~b0 &&& b1),
   b5 ^^^ (~~~b6 &&& b7),
   b6 ^^^ (~~~b7 &&& b8),
   b7 ^^^ (~~~b8 &&& b9),
   b8 ^^^ (~~~b9 &&& b5),
   b9 ^^^ (~~~b5 &&& b6),
   b10 ^^^ (~~~b11 &&& b12),
   b11 ^^^ (~~~b12 &&& b13),
   b12 ^^^ (~~~b13 &&& b14),
   b13 ^^^ (~~~b14 &&& b10),
   b14 ^^^ (~~~b10 &&& b11),
   b15 ^^^ (~~~b16 &&& b17),
   b16 ^^^ (~~~b17 &&& b18),
   b17 ^^^ (~~~b18 &&& b19),
   b18 ^^^ (~~~b19 &&& b15),
   b19 ^^^ (~~~b15 &&& b16),
   b20 ^^^ (~~~b21 &&& b22),
   b21 ^^^ (~~~b22 &&& b23),
   b22 ^^^ (~~~b23 &&& b24),
   b23 ^^^ (~~~b24 &&& b20),
   b24 ^^^ (~~~b20 &&& b21)]

theorem round_eq_roundX (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r = roundX l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r := by
  simp only [round, iota, chi, rhoPi, theta, lane, rho, roundX, List.ofFn_succ, List.ofFn_zero]
  rfl

theorem round_getD_0 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 0 0 =
      ((l0 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 0 ^^^ (~~~((l6 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 44) &&& ((l12 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 43))) ^^^ r := by
  rw [round_eq_roundX]; rfl

theorem round_getD_1 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 1 0 =
      (l6 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 44 ^^^ (~~~((l12 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 43) &&& ((l18 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 21)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_2 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 2 0 =
      (l12 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 43 ^^^ (~~~((l18 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 21) &&& ((l24 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 14)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_3 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 3 0 =
      (l18 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 21 ^^^ (~~~((l24 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 14) &&& ((l0 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 0)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_4 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 4 0 =
      (l24 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 14 ^^^ (~~~((l0 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 0) &&& ((l6 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 44)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_5 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 5 0 =
      (l3 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 28 ^^^ (~~~((l9 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 20) &&& ((l10 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 3)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_6 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 6 0 =
      (l9 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 20 ^^^ (~~~((l10 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 3) &&& ((l16 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 45)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_7 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 7 0 =
      (l10 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 3 ^^^ (~~~((l16 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 45) &&& ((l22 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 61)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_8 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 8 0 =
      (l16 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 45 ^^^ (~~~((l22 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 61) &&& ((l3 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 28)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_9 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 9 0 =
      (l22 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 61 ^^^ (~~~((l3 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 28) &&& ((l9 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 20)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_10 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 10 0 =
      (l1 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 1 ^^^ (~~~((l7 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 6) &&& ((l13 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 25)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_11 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 11 0 =
      (l7 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 6 ^^^ (~~~((l13 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 25) &&& ((l19 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 8)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_12 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 12 0 =
      (l13 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 25 ^^^ (~~~((l19 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 8) &&& ((l20 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 18)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_13 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 13 0 =
      (l19 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 8 ^^^ (~~~((l20 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 18) &&& ((l1 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 1)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_14 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 14 0 =
      (l20 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 18 ^^^ (~~~((l1 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 1) &&& ((l7 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 6)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_15 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 15 0 =
      (l4 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 27 ^^^ (~~~((l5 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 36) &&& ((l11 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 10)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_16 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 16 0 =
      (l5 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 36 ^^^ (~~~((l11 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 10) &&& ((l17 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 15)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_17 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 17 0 =
      (l11 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 10 ^^^ (~~~((l17 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 15) &&& ((l23 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 56)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_18 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 18 0 =
      (l17 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 15 ^^^ (~~~((l23 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 56) &&& ((l4 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 27)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_19 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 19 0 =
      (l23 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 56 ^^^ (~~~((l4 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 27) &&& ((l5 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 36)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_20 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 20 0 =
      (l2 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 62 ^^^ (~~~((l8 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 55) &&& ((l14 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 39)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_21 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 21 0 =
      (l8 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 55 ^^^ (~~~((l14 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 39) &&& ((l15 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 41)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_22 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 22 0 =
      (l14 ^^^ ((l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23) ^^^ (l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20).rotateLeft 1)).rotateLeft 39 ^^^ (~~~((l15 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 41) &&& ((l21 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 2)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_23 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 23 0 =
      (l15 ^^^ ((l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24) ^^^ (l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21).rotateLeft 1)).rotateLeft 41 ^^^ (~~~((l21 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 2) &&& ((l2 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 62)) := by
  rw [round_eq_roundX]; rfl

theorem round_getD_24 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 r : BitVec 64) :
    (round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] r).getD 24 0 =
      (l21 ^^^ ((l0 ^^^ l5 ^^^ l10 ^^^ l15 ^^^ l20) ^^^ (l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22).rotateLeft 1)).rotateLeft 2 ^^^ (~~~((l2 ^^^ ((l1 ^^^ l6 ^^^ l11 ^^^ l16 ^^^ l21) ^^^ (l3 ^^^ l8 ^^^ l13 ^^^ l18 ^^^ l23).rotateLeft 1)).rotateLeft 62) &&& ((l8 ^^^ ((l2 ^^^ l7 ^^^ l12 ^^^ l17 ^^^ l22) ^^^ (l4 ^^^ l9 ^^^ l14 ^^^ l19 ^^^ l24).rotateLeft 1)).rotateLeft 55)) := by
  rw [round_eq_roundX]; rfl

/-- Rounds 0 .. k-1 of Keccak-f[1600]. -/
def rounds (k : Nat) (a : Lanes) : Lanes :=
  (rc.take k).foldl round a

def keccakF (a : Lanes) : Lanes := rounds 24 a

/-! Known-answer test: Keccak-f[1600] of the all-zero state (from the Keccak team's
    `KeccakF-1600-IntermediateValues.txt`). -/
def zeroState : Lanes := List.replicate 25 0

#guard (keccakF zeroState).take 3 ==
  [0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE]

end KeccakBin.Ref
