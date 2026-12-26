/-
Verbatim copy of the Keccak-f[1600] part of the repository specification
`lean/Spec/Shake256.lean` (namespace `Spec.Keccak`, definitions `rotations` through
`permute`). The repository's `lean/` project uses a newer toolchain than Janus, so the
definitions are copied rather than imported; `check.py` asserts that every line between the
markers below appears verbatim, in order, in that file.
-/
namespace Spec.Keccak

-- BEGIN VERBATIM
abbrev Lane := BitVec 64
abbrev State := Array Lane

/-- FIPS 202 Table 2 in row order x + 5y. -/
def rotations : Array Nat := #[0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39,
  41,45,15,21,8, 18,2,61,56,14]

/-- FIPS 202 Algorithm 5, evaluated for the 24 rounds of Keccak-f[1600]. -/
def rc : Array Lane := #[
  0x0000000000000001,0x0000000000008082,0x800000000000808a,0x8000000080008000,
  0x000000000000808b,0x0000000080000001,0x8000000080008081,0x8000000000008009,
  0x000000000000008a,0x0000000000000088,0x0000000080008009,0x000000008000000a,
  0x000000008000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
  0x8000000000008002,0x8000000000000080,0x000000000000800a,0x800000008000000a,
  0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008]

def parity (a : State) (x : Nat) : Lane :=
  a[x]! ^^^ a[x+5]! ^^^ a[x+10]! ^^^ a[x+15]! ^^^ a[x+20]!

def delta (a : State) (x : Nat) : Lane :=
  parity a ((x+4)%5) ^^^ (parity a ((x+1)%5)).rotateLeft 1

def theta (a : State) (i : Nat) : Lane := a[i]! ^^^ delta a (i%5)

def rhoPi (a : State) (i : Nat) : Lane :=
  let x := i%5
  let y := i/5
  let src := (x + 3*y)%5 + 5*x
  (theta a src).rotateLeft rotations[src]!

def chi (b : State) (i : Nat) : Lane :=
  let row := i/5*5
  b[i]! ^^^ ((~~~b[row+(i+1)%5]!) &&& b[row+(i+2)%5]!)

def round (a : State) (constant : Lane) : State := Id.run do
  let b := Array.ofFn (n := 25) fun i => rhoPi a i.val
  return Array.ofFn (n := 25) fun i =>
    if i.val = 0 then chi b i.val ^^^ constant else chi b i.val

def permute (a : State) : State := rc.foldl round a
-- END VERBATIM

end Spec.Keccak
