/-!
# FIPS 202 Keccak-f[1600], Sponge, SHAKE128, and SHAKE256

Zero-dependency executable specification of FIPS 202 over 64-bit lanes (`BitVec 64`)
and byte lists (`List UInt8`). Uses a flat 25-lane state structure so single-permutation
KATs reduce directly inside the Lean 4 kernel under `decide` without `native_decide`.
-/

namespace Spec.Keccak

abbrev Lane := BitVec 64

/-- 1600-bit Keccak state in row-major order: lane index `i = x + 5 * y`. -/
structure State where
  l0  : Lane
  l1  : Lane
  l2  : Lane
  l3  : Lane
  l4  : Lane
  l5  : Lane
  l6  : Lane
  l7  : Lane
  l8  : Lane
  l9  : Lane
  l10 : Lane
  l11 : Lane
  l12 : Lane
  l13 : Lane
  l14 : Lane
  l15 : Lane
  l16 : Lane
  l17 : Lane
  l18 : Lane
  l19 : Lane
  l20 : Lane
  l21 : Lane
  l22 : Lane
  l23 : Lane
  l24 : Lane
  deriving Repr, DecidableEq

/-- All-zero 1600-bit Keccak state. -/
def State.zero : State :=
  ⟨0, 0, 0, 0, 0,
   0, 0, 0, 0, 0,
   0, 0, 0, 0, 0,
   0, 0, 0, 0, 0,
   0, 0, 0, 0, 0⟩

/-- Read lane `i` (`0 ≤ i < 25`). Returns `0` if out of range. -/
def State.get (s : State) : Nat → Lane
  | 0  => s.l0  | 1  => s.l1  | 2  => s.l2  | 3  => s.l3  | 4  => s.l4
  | 5  => s.l5  | 6  => s.l6  | 7  => s.l7  | 8  => s.l8  | 9  => s.l9
  | 10 => s.l10 | 11 => s.l11 | 12 => s.l12 | 13 => s.l13 | 14 => s.l14
  | 15 => s.l15 | 16 => s.l16 | 17 => s.l17 | 18 => s.l18 | 19 => s.l19
  | 20 => s.l20 | 21 => s.l21 | 22 => s.l22 | 23 => s.l23 | 24 => s.l24
  | _  => 0#64

/-- Update lane `i` (`0 ≤ i < 25`). No-op if out of range. -/
def State.set (s : State) (i : Nat) (v : Lane) : State :=
  match i with
  | 0  => { s with l0  := v } | 1  => { s with l1  := v } | 2  => { s with l2  := v }
  | 3  => { s with l3  := v } | 4  => { s with l4  := v } | 5  => { s with l5  := v }
  | 6  => { s with l6  := v } | 7  => { s with l7  := v } | 8  => { s with l8  := v }
  | 9  => { s with l9  := v } | 10 => { s with l10 := v } | 11 => { s with l11 := v }
  | 12 => { s with l12 := v } | 13 => { s with l13 := v } | 14 => { s with l14 := v }
  | 15 => { s with l15 := v } | 16 => { s with l16 := v } | 17 => { s with l17 := v }
  | 18 => { s with l18 := v } | 19 => { s with l19 := v } | 20 => { s with l20 := v }
  | 21 => { s with l21 := v } | 22 => { s with l22 := v } | 23 => { s with l23 := v }
  | 24 => { s with l24 := v } | _  => s

/-- Convert state to a 25-element list of lanes in row-major order. -/
def State.toList (s : State) : List Lane :=
  [ s.l0,  s.l1,  s.l2,  s.l3,  s.l4,
    s.l5,  s.l6,  s.l7,  s.l8,  s.l9,
    s.l10, s.l11, s.l12, s.l13, s.l14,
    s.l15, s.l16, s.l17, s.l18, s.l19,
    s.l20, s.l21, s.l22, s.l23, s.l24 ]

/-- FIPS 202 Table 2 rotation offsets in row-major order `x + 5 * y`. -/
def rotations : List Nat :=
  [ 0,  1, 62, 28, 27,
   36, 44,  6, 55, 20,
    3, 10, 43, 25, 39,
   41, 45, 15, 21,  8,
   18,  2, 61, 56, 14 ]

/-- FIPS 202 Algorithm 5 round constants `RC[0..23]` for Keccak-f[1600]. -/
def rc : List Lane :=
  [ 0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808a#64, 0x8000000080008000#64,
    0x000000000000808b#64, 0x0000000080000001#64, 0x8000000080008081#64, 0x8000000000008009#64,
    0x000000000000008a#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000a#64,
    0x000000008000808b#64, 0x800000000000008b#64, 0x8000000000008089#64, 0x8000000000008003#64,
    0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800a#64, 0x800000008000000a#64,
    0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64 ]

/-- FIPS 202 §3.2.1 `θ` (column parity diffusion). -/
def theta (a : State) : State :=
  let c0 := a.l0 ^^^ a.l5  ^^^ a.l10 ^^^ a.l15 ^^^ a.l20
  let c1 := a.l1 ^^^ a.l6  ^^^ a.l11 ^^^ a.l16 ^^^ a.l21
  let c2 := a.l2 ^^^ a.l7  ^^^ a.l12 ^^^ a.l17 ^^^ a.l22
  let c3 := a.l3 ^^^ a.l8  ^^^ a.l13 ^^^ a.l18 ^^^ a.l23
  let c4 := a.l4 ^^^ a.l9  ^^^ a.l14 ^^^ a.l19 ^^^ a.l24
  let d0 := c4 ^^^ c1.rotateLeft 1
  let d1 := c0 ^^^ c2.rotateLeft 1
  let d2 := c1 ^^^ c3.rotateLeft 1
  let d3 := c2 ^^^ c4.rotateLeft 1
  let d4 := c3 ^^^ c0.rotateLeft 1
  ⟨ a.l0  ^^^ d0, a.l1  ^^^ d1, a.l2  ^^^ d2, a.l3  ^^^ d3, a.l4  ^^^ d4,
    a.l5  ^^^ d0, a.l6  ^^^ d1, a.l7  ^^^ d2, a.l8  ^^^ d3, a.l9  ^^^ d4,
    a.l10 ^^^ d0, a.l11 ^^^ d1, a.l12 ^^^ d2, a.l13 ^^^ d3, a.l14 ^^^ d4,
    a.l15 ^^^ d0, a.l16 ^^^ d1, a.l17 ^^^ d2, a.l18 ^^^ d3, a.l19 ^^^ d4,
    a.l20 ^^^ d0, a.l21 ^^^ d1, a.l22 ^^^ d2, a.l23 ^^^ d3, a.l24 ^^^ d4 ⟩

/-- FIPS 202 §3.2.2–§3.2.3 `π ∘ ρ`: `B[y, (2x + 3y) mod 5] = rotl(A[x, y], r[x, y])`. -/
def rhoPi (t : State) : State :=
  ⟨ t.l0,
    t.l6.rotateLeft 44,  t.l12.rotateLeft 43, t.l18.rotateLeft 21, t.l24.rotateLeft 14,
    t.l3.rotateLeft 28,  t.l9.rotateLeft 20,  t.l10.rotateLeft 3,  t.l16.rotateLeft 45, t.l22.rotateLeft 61,
    t.l1.rotateLeft 1,   t.l7.rotateLeft 6,   t.l13.rotateLeft 25, t.l19.rotateLeft 8,  t.l20.rotateLeft 18,
    t.l4.rotateLeft 27,  t.l5.rotateLeft 36,  t.l11.rotateLeft 10, t.l17.rotateLeft 15, t.l23.rotateLeft 56,
    t.l2.rotateLeft 62,  t.l8.rotateLeft 55,  t.l14.rotateLeft 39, t.l15.rotateLeft 41, t.l21.rotateLeft 2 ⟩

/-- Single row of FIPS 202 §3.2.4 `χ`. -/
def chiRow (x0 x1 x2 x3 x4 : Lane) : Lane × Lane × Lane × Lane × Lane :=
  ( x0 ^^^ ((~~~x1) &&& x2),
    x1 ^^^ ((~~~x2) &&& x3),
    x2 ^^^ ((~~~x3) &&& x4),
    x3 ^^^ ((~~~x4) &&& x0),
    x4 ^^^ ((~~~x0) &&& x1) )

/-- FIPS 202 §3.2.4 `χ` (nonlinear row mixing). -/
def chi (b : State) : State :=
  let (r0,  r1,  r2,  r3,  r4)  := chiRow b.l0  b.l1  b.l2  b.l3  b.l4
  let (r5,  r6,  r7,  r8,  r9)  := chiRow b.l5  b.l6  b.l7  b.l8  b.l9
  let (r10, r11, r12, r13, r14) := chiRow b.l10 b.l11 b.l12 b.l13 b.l14
  let (r15, r16, r17, r18, r19) := chiRow b.l15 b.l16 b.l17 b.l18 b.l19
  let (r20, r21, r22, r23, r24) := chiRow b.l20 b.l21 b.l22 b.l23 b.l24
  ⟨ r0,  r1,  r2,  r3,  r4,
    r5,  r6,  r7,  r8,  r9,
    r10, r11, r12, r13, r14,
    r15, r16, r17, r18, r19,
    r20, r21, r22, r23, r24 ⟩

/-- FIPS 202 §3.2.5 `ι` (round constant injection into lane `(0, 0)`). -/
def iota (s : State) (c : Lane) : State :=
  { s with l0 := s.l0 ^^^ c }

/-- Single round `Rnd(A, RC) = ι(χ(π(ρ(θ(A)))), RC)` of Keccak-f[1600]. -/
def round (a : State) (c : Lane) : State :=
  iota (chi (rhoPi (theta a))) c

/-- FIPS 202 Algorithm 7 `Keccak-p[1600, 24]` (`Keccak-f[1600]`). -/
def keccakF1600 (a : State) : State :=
  rc.foldl round a

/-- XOR byte `b` into lane `pos / 8` at little-endian byte offset `pos % 8`. -/
def xorByte (a : State) (pos : Nat) (b : UInt8) : State :=
  let laneIdx := pos / 8
  let shift := 8 * (pos % 8)
  let shifted : Lane := BitVec.ofNat 64 b.toNat <<< shift
  a.set laneIdx (a.get laneIdx ^^^ shifted)

/-- Extract little-endian byte at offset `pos` from the state. -/
def extractByte (a : State) (pos : Nat) : UInt8 :=
  let lane := a.get (pos / 8)
  let shift := 8 * (pos % 8)
  UInt8.ofNat ((lane >>> shift).toNat % 256)

/-- Absorb one byte at rate `rate` bytes, permuting whenever a full rate block completes. -/
def absorbByte (rate : Nat) (st : State × Nat) (b : UInt8) : State × Nat :=
  let lanes := xorByte st.1 st.2 b
  if st.2 + 1 = rate then (keccakF1600 lanes, 0) else (lanes, st.2 + 1)

/-- Absorb a byte list into the Keccak sponge at byte rate `rate`. -/
def absorb (rate : Nat) (msg : List UInt8) : State × Nat :=
  msg.foldl (absorbByte rate) (State.zero, 0)

/-- Apply domain separation byte and `pad10*1` final bit `0x80` at byte `rate - 1`, then permute. -/
def finalize (rate : Nat) (domainSep : UInt8) (st : State × Nat) : State :=
  keccakF1600 (xorByte (xorByte st.1 st.2 domainSep) (rate - 1) 0x80)

/-- Squeeze `n` bytes from a finalized sponge state at byte rate `rate`. -/
def squeeze (rate : Nat) (a : State) (pos : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 =>
    let (block, atPos) := if pos = rate then (keccakF1600 a, 0) else (a, pos)
    extractByte block atPos :: squeeze rate block (atPos + 1) n

/-- General Keccak sponge with byte rate `rate` and domain separation byte `domainSep`. -/
def sponge (rate : Nat) (domainSep : UInt8) (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  squeeze rate (finalize rate domainSep (absorb rate msg)) 0 outLen

/-- SHAKE128 rate in bytes: `(1600 - 256) / 8 = 168`. -/
def shake128Rate : Nat := 168

/-- SHAKE256 rate in bytes: `(1600 - 512) / 8 = 136`. -/
def shake256Rate : Nat := 136

/-- SHAKE domain separation + first pad bit: `1111 || 1` in LSB-first order = `0x1f`. -/
def shakeDomainSep : UInt8 := 0x1f

/-- FIPS 202 §6.2 `SHAKE128(M, 8 * outLen)` returning `outLen` bytes. -/
def shake128 (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  sponge shake128Rate shakeDomainSep msg outLen

/-- FIPS 202 §6.2 `SHAKE256(M, 8 * outLen)` returning `outLen` bytes. -/
def shake256 (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  sponge shake256Rate shakeDomainSep msg outLen

/-- Incremental XOF squeezing state (used by FIPS 204 rejection sampling). -/
structure XofState where
  rate : Nat
  state : State
  pos : Nat
  deriving Repr, DecidableEq

/-- Initialize an incremental SHAKE128 XOF stream after absorbing `msg`. -/
def XofState.initShake128 (msg : List UInt8) : XofState :=
  { rate := shake128Rate
    state := finalize shake128Rate shakeDomainSep (absorb shake128Rate msg)
    pos := 0 }

/-- Initialize an incremental SHAKE256 XOF stream after absorbing `msg`. -/
def XofState.initShake256 (msg : List UInt8) : XofState :=
  { rate := shake256Rate
    state := finalize shake256Rate shakeDomainSep (absorb shake256Rate msg)
    pos := 0 }

/-- Squeeze one byte from an incremental XOF stream. -/
def XofState.nextByte (x : XofState) : UInt8 × XofState :=
  let (st, p) := if x.pos = x.rate then (keccakF1600 x.state, 0) else (x.state, x.pos)
  (extractByte st p, { x with state := st, pos := p + 1 })

/-- Squeeze `k` bytes from an incremental XOF stream. -/
def XofState.takeBytes (x : XofState) : Nat → List UInt8 × XofState
  | 0 => ([], x)
  | k + 1 =>
    let (b, x1) := x.nextByte
    let (rest, x2) := x1.takeBytes k
    (b :: rest, x2)

theorem squeeze_length (rate : Nat) (a : State) (pos n : Nat) :
    (squeeze rate a pos n).length = n := by
  induction n generalizing a pos with
  | zero => rfl
  | succ n ih => simp [squeeze, ih]

theorem sponge_length (rate : Nat) (domainSep : UInt8) (msg : List UInt8) (n : Nat) :
    (sponge rate domainSep msg n).length = n :=
  squeeze_length rate _ 0 n

theorem shake128_length (msg : List UInt8) (n : Nat) :
    (shake128 msg n).length = n :=
  sponge_length shake128Rate shakeDomainSep msg n

theorem shake256_length (msg : List UInt8) (n : Nat) :
    (shake256 msg n).length = n :=
  sponge_length shake256Rate shakeDomainSep msg n

end Spec.Keccak
