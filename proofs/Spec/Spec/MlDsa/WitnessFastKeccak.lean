import Spec.Fips204

/-!
# Keccak-f[1600] on natural numbers, equal to the specification permutation
-/

set_option maxRecDepth 10000
set_option autoImplicit false

namespace Spec.MlDsa.WitnessFast

open Spec.Keccak Spec.Fips204

noncomputable section
structure NState where
  mk ::
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat
  a8 : Nat
  a9 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a13 : Nat
  a14 : Nat
  a15 : Nat
  a16 : Nat
  a17 : Nat
  a18 : Nat
  a19 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat
  a23 : Nat
  a24 : Nat


def chiF (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 rc : Nat) : NState :=
  .mk (Nat.xor (Nat.xor b0 (Nat.xor b2 (Nat.land b1 b2))) rc) (Nat.xor b1 (Nat.xor b3 (Nat.land b2 b3)))
    (Nat.xor b2 (Nat.xor b4 (Nat.land b3 b4)))
    (Nat.xor b3 (Nat.xor b0 (Nat.land b4 b0)))
    (Nat.xor b4 (Nat.xor b1 (Nat.land b0 b1)))
    (Nat.xor b5 (Nat.xor b7 (Nat.land b6 b7)))
    (Nat.xor b6 (Nat.xor b8 (Nat.land b7 b8)))
    (Nat.xor b7 (Nat.xor b9 (Nat.land b8 b9)))
    (Nat.xor b8 (Nat.xor b5 (Nat.land b9 b5)))
    (Nat.xor b9 (Nat.xor b6 (Nat.land b5 b6)))
    (Nat.xor b10 (Nat.xor b12 (Nat.land b11 b12)))
    (Nat.xor b11 (Nat.xor b13 (Nat.land b12 b13)))
    (Nat.xor b12 (Nat.xor b14 (Nat.land b13 b14)))
    (Nat.xor b13 (Nat.xor b10 (Nat.land b14 b10)))
    (Nat.xor b14 (Nat.xor b11 (Nat.land b10 b11)))
    (Nat.xor b15 (Nat.xor b17 (Nat.land b16 b17)))
    (Nat.xor b16 (Nat.xor b18 (Nat.land b17 b18)))
    (Nat.xor b17 (Nat.xor b19 (Nat.land b18 b19)))
    (Nat.xor b18 (Nat.xor b15 (Nat.land b19 b15)))
    (Nat.xor b19 (Nat.xor b16 (Nat.land b15 b16)))
    (Nat.xor b20 (Nat.xor b22 (Nat.land b21 b22)))
    (Nat.xor b21 (Nat.xor b23 (Nat.land b22 b23)))
    (Nat.xor b22 (Nat.xor b24 (Nat.land b23 b24)))
    (Nat.xor b23 (Nat.xor b20 (Nat.land b24 b20)))
    (Nat.xor b24 (Nat.xor b21 (Nat.land b20 b21)))

def rhoF (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 d0 d1 d2 d3 d4 rc : Nat) : NState :=
  chiF (Nat.xor a0 d0)
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a6 d1) 44) 18446744073709551616) (Nat.shiftRight (Nat.xor a6 d1) 20))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a12 d2) 43) 18446744073709551616) (Nat.shiftRight (Nat.xor a12 d2) 21))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a18 d3) 21) 18446744073709551616) (Nat.shiftRight (Nat.xor a18 d3) 43))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a24 d4) 14) 18446744073709551616) (Nat.shiftRight (Nat.xor a24 d4) 50))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a3 d3) 28) 18446744073709551616) (Nat.shiftRight (Nat.xor a3 d3) 36))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a9 d4) 20) 18446744073709551616) (Nat.shiftRight (Nat.xor a9 d4) 44))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a10 d0) 3) 18446744073709551616) (Nat.shiftRight (Nat.xor a10 d0) 61))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a16 d1) 45) 18446744073709551616) (Nat.shiftRight (Nat.xor a16 d1) 19))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a22 d2) 61) 18446744073709551616) (Nat.shiftRight (Nat.xor a22 d2) 3))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a1 d1) 1) 18446744073709551616) (Nat.shiftRight (Nat.xor a1 d1) 63))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a7 d2) 6) 18446744073709551616) (Nat.shiftRight (Nat.xor a7 d2) 58))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a13 d3) 25) 18446744073709551616) (Nat.shiftRight (Nat.xor a13 d3) 39))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a19 d4) 8) 18446744073709551616) (Nat.shiftRight (Nat.xor a19 d4) 56))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a20 d0) 18) 18446744073709551616) (Nat.shiftRight (Nat.xor a20 d0) 46))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a4 d4) 27) 18446744073709551616) (Nat.shiftRight (Nat.xor a4 d4) 37))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a5 d0) 36) 18446744073709551616) (Nat.shiftRight (Nat.xor a5 d0) 28))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a11 d1) 10) 18446744073709551616) (Nat.shiftRight (Nat.xor a11 d1) 54))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a17 d2) 15) 18446744073709551616) (Nat.shiftRight (Nat.xor a17 d2) 49))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a23 d3) 56) 18446744073709551616) (Nat.shiftRight (Nat.xor a23 d3) 8))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a2 d2) 62) 18446744073709551616) (Nat.shiftRight (Nat.xor a2 d2) 2))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a8 d3) 55) 18446744073709551616) (Nat.shiftRight (Nat.xor a8 d3) 9))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a14 d4) 39) 18446744073709551616) (Nat.shiftRight (Nat.xor a14 d4) 25))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a15 d0) 41) 18446744073709551616) (Nat.shiftRight (Nat.xor a15 d0) 23))
    (Nat.lor (Nat.mod (Nat.shiftLeft (Nat.xor a21 d1) 2) 18446744073709551616) (Nat.shiftRight (Nat.xor a21 d1) 62)) rc

def thF (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 c0 c1 c2 c3 c4 rc : Nat) : NState :=
  rhoF a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
    (Nat.xor c4 (Nat.lor (Nat.mod (Nat.shiftLeft c1 1) 18446744073709551616) (Nat.shiftRight c1 63)))
    (Nat.xor c0 (Nat.lor (Nat.mod (Nat.shiftLeft c2 1) 18446744073709551616) (Nat.shiftRight c2 63)))
    (Nat.xor c1 (Nat.lor (Nat.mod (Nat.shiftLeft c3 1) 18446744073709551616) (Nat.shiftRight c3 63)))
    (Nat.xor c2 (Nat.lor (Nat.mod (Nat.shiftLeft c4 1) 18446744073709551616) (Nat.shiftRight c4 63)))
    (Nat.xor c3 (Nat.lor (Nat.mod (Nat.shiftLeft c0 1) 18446744073709551616) (Nat.shiftRight c0 63))) rc

def roundF (s : NState) (rc : Nat) : NState :=
  NState.casesOn s fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => thF a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
    (Nat.xor a0 (Nat.xor a5 (Nat.xor a10 (Nat.xor a15 a20))))
    (Nat.xor a1 (Nat.xor a6 (Nat.xor a11 (Nat.xor a16 a21))))
    (Nat.xor a2 (Nat.xor a7 (Nat.xor a12 (Nat.xor a17 a22))))
    (Nat.xor a3 (Nat.xor a8 (Nat.xor a13 (Nat.xor a18 a23))))
    (Nat.xor a4 (Nat.xor a9 (Nat.xor a14 (Nat.xor a19 a24)))) rc

def permF (s : NState) : NState :=
  (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF (roundF s 1) 32898) 9223372036854808714) 9223372039002292224) 32907) 2147483649) 9223372039002292353) 9223372036854808585) 138) 136) 2147516425) 2147483658) 2147516555) 9223372036854775947) 9223372036854808713) 9223372036854808579) 9223372036854808578) 9223372036854775936) 32778) 9223372039002259466) 9223372039002292353) 9223372036854808704) 2147483649) 9223372039002292232)

def splitF (S : Nat) : NState :=
  .mk (Nat.mod (Nat.shiftRight S 0) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 64) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 128) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 192) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 256) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 320) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 384) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 448) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 512) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 576) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 640) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 704) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 768) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 832) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 896) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 960) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1024) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1088) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1152) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1216) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1280) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1344) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1408) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1472) 18446744073709551616)
    (Nat.mod (Nat.shiftRight S 1536) 18446744073709551616)

def joinF (s : NState) : Nat :=
  NState.casesOn s fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => (Nat.add a0 (Nat.mul 18446744073709551616 (Nat.add a1 (Nat.mul 18446744073709551616 (Nat.add a2 (Nat.mul 18446744073709551616 (Nat.add a3 (Nat.mul 18446744073709551616 (Nat.add a4 (Nat.mul 18446744073709551616 (Nat.add a5 (Nat.mul 18446744073709551616 (Nat.add a6 (Nat.mul 18446744073709551616 (Nat.add a7 (Nat.mul 18446744073709551616 (Nat.add a8 (Nat.mul 18446744073709551616 (Nat.add a9 (Nat.mul 18446744073709551616 (Nat.add a10 (Nat.mul 18446744073709551616 (Nat.add a11 (Nat.mul 18446744073709551616 (Nat.add a12 (Nat.mul 18446744073709551616 (Nat.add a13 (Nat.mul 18446744073709551616 (Nat.add a14 (Nat.mul 18446744073709551616 (Nat.add a15 (Nat.mul 18446744073709551616 (Nat.add a16 (Nat.mul 18446744073709551616 (Nat.add a17 (Nat.mul 18446744073709551616 (Nat.add a18 (Nat.mul 18446744073709551616 (Nat.add a19 (Nat.mul 18446744073709551616 (Nat.add a20 (Nat.mul 18446744073709551616 (Nat.add a21 (Nat.mul 18446744073709551616 (Nat.add a22 (Nat.mul 18446744073709551616 (Nat.add a23 (Nat.mul 18446744073709551616 a24))))))))))))))))))))))))))))))))))))))))))))))))

def kF (S : Nat) : Nat := joinF (permF (splitF S))

/-! ### Correctness of the numeric Keccak permutation -/

theorem nxor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem nland (a b : Nat) : Nat.land a b = a &&& b := rfl

/-- Componentwise numeric image of a state. -/
def toNS (s : State) : NState :=
  ⟨s.l0.toNat, s.l1.toNat, s.l2.toNat, s.l3.toNat, s.l4.toNat, s.l5.toNat, s.l6.toNat, s.l7.toNat,
   s.l8.toNat, s.l9.toNat, s.l10.toNat, s.l11.toNat, s.l12.toNat, s.l13.toNat, s.l14.toNat,
   s.l15.toNat, s.l16.toNat, s.l17.toNat, s.l18.toNat, s.l19.toNat, s.l20.toNat, s.l21.toNat,
   s.l22.toNat, s.l23.toNat, s.l24.toNat⟩

theorem xor_toNat' (x y : Lane) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
theorem and_toNat' (x y : Lane) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm

theorem rot_toNat (x : Lane) (r s : Nat) (h : r + s = 64) (hs : 0 < s) :
    Nat.lor (Nat.mod (Nat.shiftLeft x.toNat r) 18446744073709551616) (Nat.shiftRight x.toNat s)
      = (x.rotateLeft r).toNat := by
  rw [BitVec.toNat_rotateLeft]
  have h1 : r % 64 = r := Nat.mod_eq_of_lt (by omega)
  have h2 : 64 - r = s := by omega
  rw [h1, h2]; rfl

theorem chi_lane (x y z : Lane) : x ^^^ (z ^^^ (y &&& z)) = x ^^^ (~~~y &&& z) := by
  congr 1
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases y[i] <;> cases z[i] <;> rfl

theorem xor5 (a b c d e : Lane) : a ^^^ (b ^^^ (c ^^^ (d ^^^ e))) = a ^^^ b ^^^ c ^^^ d ^^^ e := by
  simp only [BitVec.xor_assoc]

theorem roundF_eq (s : State) (c : Lane) : roundF (toNS s) c.toNat = toNS (Spec.Keccak.round s c) := by
  cases s
  simp only [roundF, toNS, thF, rhoF, chiF, xor_toNat', and_toNat',
    rot_toNat _ 1 63 rfl (by decide), rot_toNat _ 44 20 rfl (by decide), rot_toNat _ 43 21 rfl (by decide),
    rot_toNat _ 21 43 rfl (by decide), rot_toNat _ 14 50 rfl (by decide), rot_toNat _ 28 36 rfl (by decide),
    rot_toNat _ 20 44 rfl (by decide), rot_toNat _ 3 61 rfl (by decide), rot_toNat _ 45 19 rfl (by decide),
    rot_toNat _ 61 3 rfl (by decide), rot_toNat _ 6 58 rfl (by decide), rot_toNat _ 25 39 rfl (by decide),
    rot_toNat _ 8 56 rfl (by decide), rot_toNat _ 18 46 rfl (by decide), rot_toNat _ 27 37 rfl (by decide),
    rot_toNat _ 36 28 rfl (by decide), rot_toNat _ 10 54 rfl (by decide), rot_toNat _ 15 49 rfl (by decide),
    rot_toNat _ 56 8 rfl (by decide), rot_toNat _ 62 2 rfl (by decide), rot_toNat _ 55 9 rfl (by decide),
    rot_toNat _ 39 25 rfl (by decide), rot_toNat _ 41 23 rfl (by decide), rot_toNat _ 2 62 rfl (by decide),
    chi_lane, xor5]
  rfl

theorem permF_eq (s : State) : permF (toNS s) = toNS (keccakF1600 s) := by
  simp only [permF, keccakF1600, rc, List.foldl, ← roundF_eq]
  rfl

/-- Little-endian number of a lane list. -/
def listN : List Lane → Nat
  | [] => 0
  | a :: l => a.toNat + 2 ^ 64 * listN l

/-- The 1600-bit number of a state. -/
def stN (s : State) : Nat := listN s.toList

theorem add_mul_testBit (a X k j : Nat) (h : a < 2 ^ k) :
    (a + 2 ^ k * X).testBit j = if j < k then a.testBit j else X.testBit (j - k) := by
  rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add X h j

theorem listN_testBit (l : List Lane) (j : Nat) :
    (listN l).testBit j = (l.getD (j / 64) 0#64).getLsbD (j % 64) := by
  induction l generalizing j with
  | nil => simp [listN]
  | cons a l ih =>
    rw [listN, add_mul_testBit _ _ _ _ a.isLt]
    split
    · next h =>
      rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    · next h =>
      rw [ih]
      have h1 : j / 64 = (j - 64) / 64 + 1 := by omega
      have h2 : j % 64 = (j - 64) % 64 := by omega
      rw [h1, h2]; rfl

theorem get_eq (s : State) (i : Nat) : s.get i = s.toList.getD i 0#64 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
  | 21 | 22 | 23 | 24 => rfl
  | n + 25 => rfl

theorem set_toList (s : State) (i : Nat) (v : Lane) : (s.set i v).toList = s.toList.set i v := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
  | 21 | 22 | 23 | 24 => rfl
  | n + 25 => rfl

theorem listN_lane (l : List Lane) (i : Nat) :
    listN l / 2 ^ (64 * i) % 2 ^ 64 = (l.getD i 0#64).toNat := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, listN_testBit]
  by_cases h : j < 64
  · have h1 : (j + 64 * i) / 64 = i := by omega
    have h2 : (j + 64 * i) % 64 = j := by omega
    rw [h1, h2]; simp only [h, decide_true, Bool.true_and]; exact (BitVec.testBit_toNat _).symm
  · simp only [h, decide_false, Bool.false_and]
    rw [BitVec.testBit_toNat]
    exact (BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)).symm

theorem splitF_eq (s : State) : splitF (stN s) = toNS s := by
  have H : ∀ i, Nat.mod (Nat.shiftRight (stN s) (64 * i)) 18446744073709551616 = (s.toList.getD i 0#64).toNat := by
    intro i
    rw [← listN_lane]
    show (stN s >>> (64 * i)) % 18446744073709551616 = _
    rw [Nat.shiftRight_eq_div_pow]; rfl
  have e : splitF (stN s) = ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := rfl
  rw [e, H 0, H 1, H 2, H 3, H 4, H 5, H 6, H 7, H 8, H 9, H 10, H 11, H 12, H 13, H 14, H 15, H 16, H 17,
    H 18, H 19, H 20, H 21, H 22, H 23, H 24]
  rfl

theorem joinF_eq (s : State) : joinF (toNS s) = stN s := by
  show _ = listN _
  simp only [State.toList, listN, Nat.mul_zero, Nat.add_zero]
  rfl

theorem kF_eq (s : State) : kF (stN s) = stN (keccakF1600 s) := by
  rw [kF, splitF_eq, permF_eq, joinF_eq]

theorem two56 (n : Nat) : 256 ^ n = 2 ^ (8 * n) := by
  rw [Nat.pow_mul]

theorem extractByte_eq (s : State) (pos : Nat) :
    extractByte s pos = UInt8.ofNat (stN s / 256 ^ pos % 256) := by
  show UInt8.ofNat ((s.get (pos / 8) >>> (8 * (pos % 8))).toNat % 256) = _
  congr 1
  apply Nat.eq_of_testBit_eq; intro j
  rw [two56, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, stN, listN_testBit, get_eq, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
  by_cases h : j < 8
  · have h1 : (j + 8 * pos) / 64 = pos / 8 := by omega
    have h2 : (j + 8 * pos) % 64 = 8 * (pos % 8) + j := by omega
    rw [h1, h2]; rfl
  · simp [h]

theorem xorByte_eq (s : State) (pos : Nat) (b : UInt8) (h : pos < 200) :
    stN (xorByte s pos b) = stN s ^^^ (b.toNat * 256 ^ pos) := by
  unfold xorByte
  show listN (State.toList (s.set _ _)) = _
  rw [set_toList, get_eq]
  apply Nat.eq_of_testBit_eq; intro j
  rw [listN_testBit, Nat.testBit_xor, stN, listN_testBit, two56, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  have hl : s.toList.length = 25 := rfl
  have hb : ∀ i, 8 ≤ i → b.toNat.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) hi))
  by_cases hj : j / 64 = pos / 8
  · rw [hj, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, BitVec.getLsbD_xor]
    congr 1
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    by_cases h1 : 8 * pos ≤ j
    · have h2 : j % 64 - 8 * (pos % 8) = j - 8 * pos := by omega
      have h3 : ¬ j % 64 < 8 * (pos % 8) := by omega
      have h4 : j - 8 * pos < 64 := by omega
      have h5 : j % 64 < 64 := by omega
      simp [h1, h2, h3, h4, h5]
    · have h3 : j % 64 < 8 * (pos % 8) := by omega
      simp [h1, h3]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), ← List.getD_eq_getElem?_getD]
    by_cases h1 : 8 * pos ≤ j
    · rw [hb (j - 8 * pos) (by omega)]; simp
    · simp [h1]

end

end Spec.MlDsa.WitnessFast
