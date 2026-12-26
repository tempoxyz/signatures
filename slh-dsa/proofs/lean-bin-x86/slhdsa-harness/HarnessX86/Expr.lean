/-
Symbolic 64-bit expressions, a sound xor/and normalizer, and the Keccak-f[1600] round written
over expressions. Everything here is ordinary definitions and theorems; the normalizer is used
only through `norm_eval` (soundness), so a buggy normal form can only make a check fail.
-/
import HarnessX86.Spec

namespace HarnessX86

abbrev W := BitVec 64

inductive E where
  | var (n : Nat)
  | lit (n : Nat)
  | xor (a b : E)
  | and (a b : E)
  | not (a : E)
  | rol (a : E) (k : Nat)
deriving DecidableEq, Repr, Inhabited

namespace E

def eval (env : Nat → W) : E → W
  | .var n => env n
  | .lit n => BitVec.ofNat 64 n
  | .xor a b => a.eval env ^^^ b.eval env
  | .and a b => a.eval env &&& b.eval env
  | .not a => ~~~ a.eval env
  | .rol a k => (a.eval env).rotateLeft k

def tag : E → Nat
  | .var _ => 0 | .lit _ => 1 | .xor .. => 2 | .and .. => 3 | .not _ => 4 | .rol .. => 5

/-- A structural comparison (only used to choose an order; soundness never depends on it). -/
def cmp : E → E → Ordering
  | .var a, .var b => compare a b
  | .lit a, .lit b => compare a b
  | .xor a b, .xor c d => (a.cmp c).then (b.cmp d)
  | .and a b, .and c d => (a.cmp c).then (b.cmp d)
  | .not a, .not c => a.cmp c
  | .rol a k, .rol c j => (compare k j).then (a.cmp c)
  | x, y => compare x.tag y.tag

def atoms : E → List E
  | .xor a b => atoms a ++ atoms b
  | e => [e]

def insertE (x : E) : List E → List E
  | [] => [x]
  | y :: ys => if x.cmp y == .gt then y :: insertE x ys else x :: y :: ys

def sortE : List E → List E
  | [] => []
  | x :: xs => insertE x (sortE xs)

def xorL (e : E) : List E → E
  | [] => e
  | f :: fs => .xor e (xorL f fs)

def mkXor : List E → E
  | [] => .lit 0
  | e :: es => xorL e es

/-- Normal form: xor trees flattened and sorted, and-operands ordered, rotations reduced mod 64. -/
def norm : E → E
  | .var n => .var n
  | .lit n => .lit n
  | .not a => .not (norm a)
  | .rol a k => if k % 64 = 0 then norm a else .rol (norm a) (k % 64)
  | .and a b =>
    let x := norm a
    let y := norm b
    if x.cmp y == .gt then .and y x else .and x y
  | .xor a b => mkXor (sortE (atoms (norm a) ++ atoms (norm b)))

def xorAll (env : Nat → W) : List E → W
  | [] => 0
  | e :: es => e.eval env ^^^ xorAll env es

theorem xorAll_append (env : Nat → W) (l₁ l₂ : List E) :
    xorAll env (l₁ ++ l₂) = xorAll env l₁ ^^^ xorAll env l₂ := by
  induction l₁ with
  | nil => simp [xorAll]
  | cons e es ih => simp [xorAll, ih, BitVec.xor_assoc]

theorem xorAll_atoms (env : Nat → W) (e : E) : xorAll env (atoms e) = e.eval env := by
  induction e with
  | xor a b iha ihb => simp [atoms, xorAll_append, iha, ihb, eval]
  | _ => simp [atoms, xorAll]

theorem xor_left_comm' (x y z : W) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc]

theorem xorAll_insertE (env : Nat → W) (x : E) (l : List E) :
    xorAll env (insertE x l) = x.eval env ^^^ xorAll env l := by
  induction l with
  | nil => simp [insertE, xorAll]
  | cons y ys ih =>
    unfold insertE
    split
    · simp only [xorAll, ih]; exact xor_left_comm' _ _ _
    · rfl

theorem xorAll_sortE (env : Nat → W) (l : List E) : xorAll env (sortE l) = xorAll env l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortE, xorAll, xorAll_insertE, ih]

theorem eval_xorL (env : Nat → W) (e : E) (l : List E) :
    (xorL e l).eval env = e.eval env ^^^ xorAll env l := by
  induction l generalizing e with
  | nil => simp [xorL, xorAll]
  | cons f fs ih => simp [xorL, eval, ih, xorAll]

theorem eval_mkXor (env : Nat → W) (l : List E) : (mkXor l).eval env = xorAll env l := by
  cases l with
  | nil => rfl
  | cons e es => simp [mkXor, eval_xorL, xorAll]

theorem rotateLeft_mod64 (x : W) (k : Nat) : x.rotateLeft (k % 64) = x.rotateLeft k := by
  simp [BitVec.rotateLeft]

theorem norm_eval (env : Nat → W) (e : E) : (norm e).eval env = e.eval env := by
  induction e with
  | var n => rfl
  | lit n => rfl
  | not a ih => simp [norm, eval, ih]
  | rol a k ih =>
    simp only [norm]
    split
    · rename_i h
      rw [ih, eval, ← rotateLeft_mod64, h]
      have h0 : a.eval env >>> 64 = 0 := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (a.eval env).isLt]
      simp [BitVec.rotateLeft, BitVec.rotateLeftAux, h0]
    · simp [eval, ih]
  | and a b iha ihb =>
    simp only [norm]
    split
    · simp [eval, iha, ihb, BitVec.and_comm]
    · simp [eval, iha, ihb]
  | xor a b iha ihb =>
    simp [norm, eval_mkXor, xorAll_sortE, xorAll_append, xorAll_atoms, iha, ihb, eval]

end E

/-! ## The Keccak round over expressions, mirroring `Spec.Keccak` definition by definition -/

open Spec.Keccak in
section
variable (L : Nat → E)

def parE (x : Nat) : E := .xor (.xor (.xor (.xor (L x) (L (x+5))) (L (x+10))) (L (x+15))) (L (x+20))
def deltaE (x : Nat) : E := .xor (parE L ((x+4)%5)) (.rol (parE L ((x+1)%5)) 1)
def thetaE (i : Nat) : E := .xor (L i) (deltaE L (i%5))
def rhoPiE (i : Nat) : E :=
  let x := i%5
  let y := i/5
  let src := (x + 3*y)%5 + 5*x
  .rol (thetaE L src) rotations[src]!
def chiE (b : Nat → E) (i : Nat) : E :=
  let row := i/5*5
  .xor (b i) (.and (.not (b (row+(i+1)%5))) (b (row+(i+2)%5)))
def roundE (c : E) (i : Nat) : E :=
  if i = 0 then .xor (chiE (rhoPiE L) i) c else chiE (rhoPiE L) i

variable {L} {env : Nat → W} {a : Spec.Keccak.State}

theorem eval_parE (h : ∀ j, (L j).eval env = a[j]!) (x : Nat) :
    (parE L x).eval env = parity a x := by
  simp [parE, E.eval, h, parity]

theorem eval_thetaE (h : ∀ j, (L j).eval env = a[j]!) (i : Nat) :
    (thetaE L i).eval env = theta a i := by
  simp [thetaE, deltaE, E.eval, eval_parE h, theta, delta, h]

theorem eval_rhoPiE (h : ∀ j, (L j).eval env = a[j]!) (i : Nat) :
    (rhoPiE L i).eval env = rhoPi a i := by
  simp [rhoPiE, E.eval, eval_thetaE h, rhoPi]

theorem round_eq (a : Spec.Keccak.State) (c : W) : round a c =
    Array.ofFn (n := 25) fun i =>
      if i.val = 0 then chi (Array.ofFn (n := 25) fun i => rhoPi a i.val) i.val ^^^ c
      else chi (Array.ofFn (n := 25) fun i => rhoPi a i.val) i.val := rfl

theorem eval_roundE (h : ∀ j, (L j).eval env = a[j]!) {c : E} {cv : W} (hc : c.eval env = cv)
    (i : Nat) (hi : i < 25) : (roundE L c i).eval env = (round a cv)[i]! := by
  have hb : ∀ k, k < 25 → (rhoPiE L k).eval env = (Array.ofFn (n := 25) fun i => rhoPi a i.val)[k]! := by
    intro k hk
    rw [eval_rhoPiE h, getElem!_pos _ _ (by simpa using hk), Array.getElem_ofFn]
  have hchi : (chiE (rhoPiE L) i).eval env = chi (Array.ofFn (n := 25) fun i => rhoPi a i.val) i := by
    simp only [chiE, E.eval, chi]
    rw [hb i hi, hb _ (by omega), hb _ (by omega)]
  rw [round_eq, getElem!_pos _ _ (by simpa using hi), Array.getElem_ofFn]
  simp only [roundE]
  split
  · simp [E.eval, hchi, hc]
  · simp [hchi]

end

end HarnessX86
