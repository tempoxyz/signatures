/-
The abstract runs over the real bytes, one per straight-line segment of absorb, and the
Boolean checks on their results (each discharged by decide +kernel in Checks.lean).
-/
import KeccakAvx.Machine

namespace KeccakAvx

/-- The ZMM registers holding the five rows of the state (row y in lanes 0..4). -/
def rowReg (y : Nat) : Nat := [25, 26, 27, 29, 28].getD y 0

/-- The ZMM registers holding constants (permutation indices, rotation counts) during the loop. -/
def constRegs : List Nat := [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 31]

/-- A segment's start state: register values R, mask bytes K, the constant registers as the
literals cv (when cz) and every other lane as variable 100 + 8 r + j; buffer word i is 400 + i. -/
def Agen (R : Nat → G) (K : Nat → Option Nat) (cz : Bool) (cv : Nat → Nat → Nat) : Abs :=
  { R := R, K := K,
    Z := fun r j => if cz = true ∧ r ∈ constRegs then .lit (cv r j) else .var (100 + 8 * r + j),
    M := fun i => .var (400 + i) }

def cfgN : Cfg := { bv := 500, rcOn := false, rcv := 0, rcVar0 := 0, rcVar1 := 0 }
def cfgB : Cfg := { bv := 500, rcOn := true, rcv := 702, rcVar0 := 600, rcVar1 := 601 }

def noK : Nat → Option Nat := fun _ => none
def zcv : Nat → Nat → Nat := fun _ _ => 0

/-- Prologue, offsets 0 to 74. -/
def RP : Nat → G := fun r => if r = 7 then .ptr 0 0 else .v (700 + r)
def resP := runA cfgN 74 100 0 (Agen RP noK false zcv)

/-- Constant setup, offsets 114 to 352. -/
def RS : Nat → G := fun r => if r = 1 then .lo 701 31 else .v (700 + r)
def resS := runA cfgN 352 100 114 (Agen RS noK false zcv)

def cvTab : List (List Nat) := [
  [1,2,3,4,0,1,2,3], [4,0,1,2,3,4,0,1], [0,3,1,4,2,0,3,1], [0,28,1,27,62,0,28,1],
  [1,4,2,0,3,1,4,2], [44,20,6,36,55,44,20,6], [2,0,3,1,4,2,0,3], [43,3,25,10,39,43,3,25],
  [3,1,4,2,0,3,1,4], [21,45,8,15,41,21,45,8], [3,45,61,28,20,0,0,0], [41,2,62,55,39,0,0,0],
  [3,4,0,1,10,3,4,0], [2,3,4,0,9,2,3,4], [1,2,3,4,8,1,2,3], [3,4,0,1,2,3,4,0],
  [0,1,2,3,12,0,1,2], [0,44,43,21,14,0,0,0], [2,3,4,0,1,2,3,4], [0,1,2,3,4,0,1,2],
  [4,0,1,2,11,4,0,1]]

/-- The constant in lane j of constant register r. -/
def cv (r j : Nat) : Nat := (cvTab.getD (constRegs.idxOf r) []).getD j 0

/-- The opmask bytes set up by the constant segment (k1..k5). -/
def KL : Nat → Option Nat := fun k =>
  if k = 1 then some 31 else if k = 2 then some 3 else if k = 3 then some 2
  else if k = 4 then some 4 else if k = 5 then some 1 else none

def masks : List Nat := [1, 2, 3, 4, 5]

/-- Rate XOR, offsets 352 to 432 (rsi = pointer 1, the block). -/
def RX : Nat → G := fun r => if r = 6 then .ptr 1 0 else .v (700 + r)
def resX := runA cfgN 432 100 352 (Agen RX KL true cv)

/-- Two rounds, offsets 432 to 1108. -/
def RB : Nat → G := fun r => .v (700 + r)
def resB := runA cfgB 1108 400 432 (Agen RB KL true cv)

/-- Epilogue, offsets 1134 to 1171 (stores the rows back). -/
def RE : Nat → G := fun r =>
  if r = 1 then .lo 701 31 else if 7 ≤ r ∧ r ≤ 11 then .ptr 0 (40 * (r - 7)) else .v (700 + r)
def resE := runA cfgN 1171 100 1134 (Agen RE noK false zcv)

/-! ## Checks -/

def regsOk (A : Abs) (R : Nat → G) (skip : Nat) : Bool :=
  (List.range 16).all fun r => r == 4 || r == skip || A.R r == R r

def constOk (A : Abs) : Bool :=
  constRegs.all fun r => (List.range 8).all fun j => A.Z r j == .lit (cv r j)

def masksOk (A : Abs) : Bool := masks.all fun k => A.K k == KL k

def rowVar (y j : Nat) : E := .var (100 + 8 * rowReg y + j)

def RP' : Nat → G := fun r =>
  if r = 0 then .v 702 else if r = 1 then .lo 701 31 else RE r

def checkP (A : Abs) : Bool :=
  regsOk A RP' 4 && A.K 1 == some 31 &&
  (List.range 5).all fun y => (List.range 5).all fun j => A.Z (rowReg y) j == .var (400 + 5 * y + j)

def checkS (A : Abs) : Bool :=
  regsOk A RS 2 && masksOk A && constOk A &&
  (List.range 5).all fun y => (List.range 5).all fun j => A.Z (rowReg y) j == rowVar y j

/-- Row y lane j after the rate XOR: block word 5 y + j for the first 17 lanes. -/
def xE (y j : Nat) : E :=
  if y < 4 then .xor (rowVar y j) (if 5 * y + j < 17 then .var (500 + 5 * y + j) else .lit 0)
  else rowVar y j

def checkX (A : Abs) : Bool :=
  regsOk A RX 2 && A.R 2 == .lit (2 ^ 64 - 192) && masksOk A && constOk A &&
  (List.range 5).all fun y => (List.range 5).all fun j => A.Z (rowReg y) j == xE y j

/-- The lanes at the start of the body, in specification order. -/
def LB : Nat → E := fun i => if i < 25 then rowVar (i / 5) (i % 5) else .lit 0

def checkB (A : Abs) : Bool :=
  regsOk A RB 4 && masksOk A && constOk A &&
  (List.range 25).all fun i =>
    E.norm (A.Z (rowReg (i / 5)) (i % 5)) == E.norm (roundE (roundE LB (.var 600)) (.var 601) i)

def checkE (A : Abs) : Bool :=
  (List.range 25).all fun i => A.M i == rowVar (i / 5) (i % 5)

def okOpt (r : Option Abs) (c : Abs → Bool) : Bool :=
  match r with
  | some A => c A
  | none => false

end KeccakAvx
