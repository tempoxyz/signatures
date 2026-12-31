import Spec.Keccak
import Spec.Ntt
import Spec.Rounding

/-!
# FIPS 204 ML-DSA Specification (ML-DSA-44, ML-DSA-65, ML-DSA-87)

Zero-dependency executable specification of FIPS 204 parameter tables, strict canonical
wire decoders (`decodePk`, `decodeSig`), rejection/challenge sampling, and signature
verification (`verifyInternal`, `verify`).
-/

namespace Spec.Fips204

open Spec.Keccak Spec.Ntt Spec.Rounding

abbrev Bytes := List UInt8

/-- FIPS 204 Table 1 parameter set. -/
structure Params where
  /-- Matrix rows `k`. -/
  k : Nat
  /-- Matrix columns `l`. -/
  l : Nat
  /-- Private key coefficient bound `η`. -/
  eta : Nat
  /-- Number of `±1` entries in challenge polynomial `c`. -/
  tau : Nat
  /-- Collision strength of `c̃` in bits (`λ ∈ {128, 192, 256}`). -/
  lambda : Nat
  /-- Coefficient range parameter `γ₁ ∈ {2^17, 2^19}`. -/
  gamma1 : Nat
  /-- Low-order rounding range `γ₂ ∈ {(q-1)/88, (q-1)/32}`. -/
  gamma2 : Nat
  /-- Maximum total number of 1s in hint `h`. -/
  omega : Nat
  deriving Repr, DecidableEq

/-- FIPS 204 ML-DSA-44 (NIST security category 2). -/
def mlDsa44 : Params :=
  { k := 4, l := 4, eta := 2, tau := 39, lambda := 128, gamma1 := 2 ^ 17, gamma2 := 95232, omega := 80 }

/-- FIPS 204 ML-DSA-65 (NIST security category 3). -/
def mlDsa65 : Params :=
  { k := 6, l := 5, eta := 4, tau := 49, lambda := 192, gamma1 := 2 ^ 19, gamma2 := 261888, omega := 55 }

/-- FIPS 204 ML-DSA-87 (NIST security category 5). -/
def mlDsa87 : Params :=
  { k := 8, l := 7, eta := 2, tau := 60, lambda := 256, gamma1 := 2 ^ 19, gamma2 := 261888, omega := 75 }

namespace Params

/-- Byte length of challenge hash `c̃`: `λ / 4` bytes (32, 48, 64). -/
def lambdaBytes (p : Params) : Nat := p.lambda / 4

/-- Rejection bound `β = τ · η`. -/
def beta (p : Params) : Nat := p.tau * p.eta

/-- Bit width for encoding `z` coefficients (`bitlen(2γ₁ - 1)`: 18 or 20). -/
def zBits (p : Params) : Nat := if p.gamma1 = 2 ^ 17 then 18 else 20

/-- Encoded byte length of a single `z` polynomial (`32 * zBits`: 576 or 640). -/
def zPolyBytes (p : Params) : Nat := 32 * p.zBits

/-- Bit width for encoding `w₁` coefficients (`bitlen((q-1)/(2γ₂) - 1)`: 6 or 4). -/
def w1Bits (p : Params) : Nat := if p.gamma2 = 95232 then 6 else 4

/-- Bit width for encoding `s₁, s₂` coefficients (`bitlen(2η)`: 3 or 4). -/
def etaBits (p : Params) : Nat := if p.eta = 2 then 3 else 4

/-- Exact encoded public key size in bytes: `32 + 320 * k` (1312, 1952, 2592). -/
def pkBytes (p : Params) : Nat := 32 + 320 * p.k

/-- Exact encoded secret key size in bytes (2560, 4032, 4896). -/
def skBytes (p : Params) : Nat :=
  32 + 32 + 64 + 32 * (p.l + p.k) * p.etaBits + 416 * p.k

/-- Exact encoded signature size in bytes: `λ/4 + l·32·zBits + ω + k` (2420, 3309, 4627). -/
def sigBytes (p : Params) : Nat :=
  p.lambdaBytes + p.l * p.zPolyBytes + p.omega + p.k

/-- Number of high-bits buckets `m = (q - 1) / (2γ₂)` (44 or 16). -/
def highBitsBuckets (p : Params) : Nat := (Ntt.q - 1) / (2 * p.gamma2)

end Params

/-- Decoded ML-DSA public key: 32-byte seed `ρ` and `k` polynomials `t₁` (10-bit coeffs). -/
structure PublicKey where
  rho : Bytes
  t1 : Array (Array Nat)
  deriving Repr, DecidableEq

/-- Decoded ML-DSA signature: challenge hash `c̃`, `l` signed polynomials `z`, and `k` hint vectors `h`. -/
structure Signature where
  cTilde : Bytes
  z : Array (Array Int)
  h : Array (Array Bool)
  deriving Repr, DecidableEq

/-- Unpack 320 bytes into 256 10-bit coefficients in `[0, 1023]` (FIPS 204 Algorithm 18 `SimpleBitUnpack`). -/
def simpleBitUnpack10 (bytes : Array UInt8) (offset : Nat) : Array Nat :=
  (List.range 64).foldl (fun acc g =>
    let base := offset + 5 * g
    let b0 := bytes[base]!.toNat
    let b1 := bytes[base + 1]!.toNat
    let b2 := bytes[base + 2]!.toNat
    let b3 := bytes[base + 3]!.toNat
    let b4 := bytes[base + 4]!.toNat
    let v := b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296
    let c0 := v % 1024
    let c1 := (v / 1024) % 1024
    let c2 := (v / 1048576) % 1024
    let c3 := (v / 1073741824) % 1024
    acc.push c0 |>.push c1 |>.push c2 |>.push c3) #[]

/-- Strict canonical ML-DSA public key decoder (FIPS 204 Algorithm 23 `pkDecode`).
    Enforces exact byte length `p.pkBytes = 32 + 320 * p.k`. -/
def decodePk (p : Params) (bytes : Bytes) : Option PublicKey :=
  if bytes.length ≠ p.pkBytes then
    none
  else
    let arr := bytes.toArray
    let rho := bytes.take 32
    let t1 := Array.ofFn (n := p.k) fun i =>
      simpleBitUnpack10 arr (32 + 320 * i.val)
    some { rho := rho, t1 := t1 }

/-- Unpack one `z` polynomial (18-bit = 576 bytes, or 20-bit = 640 bytes) to signed integers
    in `[-(γ₁ - 1), γ₁]` (FIPS 204 Algorithm 19 `BitUnpack`). -/
def bitUnpackZPoly (p : Params) (arr : Array UInt8) (offset : Nat) : Option (Array Int) :=
  let g1 : Int := (p.gamma1 : Int)
  let raw : Array Int :=
    if p.zBits = 18 then
      (List.range 64).foldl (fun acc g =>
        let base := offset + 9 * g
        let v :=
          arr[base]!.toNat +
          arr[base + 1]!.toNat * (2 ^ 8) +
          arr[base + 2]!.toNat * (2 ^ 16) +
          arr[base + 3]!.toNat * (2 ^ 24) +
          arr[base + 4]!.toNat * (2 ^ 32) +
          arr[base + 5]!.toNat * (2 ^ 40) +
          arr[base + 6]!.toNat * (2 ^ 48) +
          arr[base + 7]!.toNat * (2 ^ 56) +
          arr[base + 8]!.toNat * (2 ^ 64)
        let w0 : Int := ((v % (2 ^ 18)) : Nat)
        let w1 : Int := (((v / (2 ^ 18)) % (2 ^ 18)) : Nat)
        let w2 : Int := (((v / (2 ^ 36)) % (2 ^ 18)) : Nat)
        let w3 : Int := (((v / (2 ^ 54)) % (2 ^ 18)) : Nat)
        acc.push (g1 - w0) |>.push (g1 - w1) |>.push (g1 - w2) |>.push (g1 - w3)) #[]
    else
      (List.range 128).foldl (fun acc g =>
        let base := offset + 5 * g
        let v :=
          arr[base]!.toNat +
          arr[base + 1]!.toNat * (2 ^ 8) +
          arr[base + 2]!.toNat * (2 ^ 16) +
          arr[base + 3]!.toNat * (2 ^ 24) +
          arr[base + 4]!.toNat * (2 ^ 32)
        let w0 : Int := ((v % (2 ^ 20)) : Nat)
        let w1 : Int := (((v / (2 ^ 20)) % (2 ^ 20)) : Nat)
        acc.push (g1 - w0) |>.push (g1 - w1)) #[]
  let lo : Int := -((p.gamma1 - 1 : Nat) : Int)
  if raw.size = 256 && raw.all (fun c => decide (lo ≤ c ∧ c ≤ g1)) then
    some raw
  else
    none

/-- Strict FIPS 204 Algorithm 21 `HintBitUnpack`.
    Checks:
    1. Exact slice length `ω + k`,
    2. Monotonically non-decreasing cuts with total hint count `≤ ω`,
    3. Strictly increasing hint indices within each polynomial,
    4. Zero trailing padding bytes `y[cut_{k-1} .. ω - 1] = 0`. -/
def hintBitUnpack (p : Params) (y : Bytes) : Option (Array (Array Bool)) :=
  if y.length ≠ p.omega + p.k then
    none
  else
    let arr := y.toArray
    let step : Option (Array (Array Bool) × Nat) → Nat → Option (Array (Array Bool) × Nat)
      | none, _ => none
      | some (polys, idx), i =>
        let cut := arr[p.omega + i]!.toNat
        if cut < idx || cut > p.omega then
          none
        else
          let count := cut - idx
          let inner := (List.range count).foldl (fun st offset =>
            match st with
            | none => none
            | some (poly, prevOpt) =>
              let pos := arr[idx + offset]!.toNat
              match prevOpt with
              | some prev =>
                if pos ≤ prev then none
                else some (poly.set! pos true, some pos)
              | none =>
                some (poly.set! pos true, some pos)) (some (Array.replicate 256 false, (none : Option Nat)))
          match inner with
          | none => none
          | some (poly, _) => some (polys.push poly, cut)
    match (List.range p.k).foldl step (some (#[], 0)) with
    | none => none
    | some (polys, totalHints) =>
      let padOk := (List.range (p.omega - totalHints)).all fun offset =>
        arr[totalHints + offset]! == 0
      if padOk then some polys else none

/-- Strict canonical ML-DSA signature decoder (FIPS 204 Algorithm 27 `sigDecode`).
    Enforces:
    - exact byte length `p.sigBytes`,
    - `z` coefficients in `[-(γ₁ - 1), γ₁]`,
    - strict `HintBitUnpack` (hint count `≤ ω`, strictly increasing indices per poly,
      zero trailing padding bytes). -/
def decodeSig (p : Params) (bytes : Bytes) : Option Signature :=
  if bytes.length ≠ p.sigBytes then
    none
  else
    let arr := bytes.toArray
    let cTilde := bytes.take p.lambdaBytes
    let zStart := p.lambdaBytes
    let zOpt := (List.range p.l).foldl (fun acc j =>
      match acc with
      | none => none
      | some zs =>
        match bitUnpackZPoly p arr (zStart + j * p.zPolyBytes) with
        | none => none
        | some poly => some (zs.push poly)) (some (#[] : Array (Array Int)))
    match zOpt with
    | none => none
    | some z =>
      let hBytes := bytes.drop (zStart + p.l * p.zPolyBytes)
      match hintBitUnpack p hBytes with
      | none => none
      | some h => some { cTilde := cTilde, z := z, h := h }

/-- Check `‖z‖∞ < γ₁ - β` across all `l` polynomials of `z`. -/
def checkZBound (p : Params) (z : Array (Array Int)) : Bool :=
  let bound : Int := ((p.gamma1 - p.beta : Nat) : Int)
  z.size == p.l &&
    z.all (fun poly =>
      poly.size == 256 &&
        poly.all (fun c => decide (-bound < c ∧ c < bound)))

/-- FIPS 204 Algorithm 16 / 28 `w1Encode`: bit-packs each `w₁` polynomial
    (6-bit for ML-DSA-44, 4-bit for ML-DSA-65/87). -/
def encodeW1Poly (w1Bits : Nat) (poly : Array Nat) : Bytes :=
  if w1Bits = 6 then
    (List.range 64).flatMap fun g =>
      let c0 := poly[4 * g]!
      let c1 := poly[4 * g + 1]!
      let c2 := poly[4 * g + 2]!
      let c3 := poly[4 * g + 3]!
      let packed := c0 + c1 * 64 + c2 * 4096 + c3 * 262144
      [ UInt8.ofNat (packed % 256),
        UInt8.ofNat ((packed / 256) % 256),
        UInt8.ofNat ((packed / 65536) % 256) ]
  else
    (List.range 128).map fun g =>
      let c0 := poly[2 * g]!
      let c1 := poly[2 * g + 1]!
      UInt8.ofNat ((c0 % 16) + (c1 % 16) * 16)

/-- FIPS 204 Algorithm 28 `w1Encode` on the full `k`-vector `w₁`. -/
def w1Encode (p : Params) (w1 : Array (Array Nat)) : Bytes :=
  (List.range p.k).flatMap fun i => encodeW1Poly p.w1Bits w1[i]!

/-- FIPS 204 Algorithm 14 `CoeffFromThreeBytes`. -/
def coeffFromThreeBytes (b0 b1 b2 : UInt8) : Option Nat :=
  let b2p := b2.toNat % 128
  let z := b2p * 65536 + b1.toNat * 256 + b0.toNat
  if z < Ntt.q then some z else none

/-- Default structural fuel for rejection sampling (exhaustion probability < 2^-10000). -/
def defaultSampleFuel : Nat := 65536

/-- Bounded-fuel loop for FIPS 204 Algorithm 30 `RejNTTPoly`. -/
def rejNTTPolyLoop : Nat → XofState → Array Nat → Option Poly
  | 0, _, acc => if acc.size = 256 then some acc else none
  | fuel + 1, xof, acc =>
    if acc.size = 256 then
      some acc
    else
      let (b0, x1) := xof.nextByte
      let (b1, x2) := x1.nextByte
      let (b2, x3) := x2.nextByte
      match coeffFromThreeBytes b0 b1 b2 with
      | some c => rejNTTPolyLoop fuel x3 (acc.push c)
      | none => rejNTTPolyLoop fuel x3 acc

/-- FIPS 204 Algorithm 30 `RejNTTPoly(ρ ‖ s ‖ r)`. -/
def rejNTTPoly (rho : Bytes) (r s : Nat) : Option Poly :=
  let xof := XofState.initShake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r])
  rejNTTPolyLoop defaultSampleFuel xof #[]

/-- FIPS 204 Algorithm 32 `ExpandA(ρ)`: generates `k × l` matrix `Â` in NTT domain. -/
def expandA (p : Params) (rho : Bytes) : Option (Array (Array Poly)) :=
  (List.range p.k).foldl (fun rowsOpt r =>
    match rowsOpt with
    | none => none
    | some rows =>
      let rowOpt := (List.range p.l).foldl (fun colsOpt s =>
        match colsOpt with
        | none => none
        | some cols =>
          match rejNTTPoly rho r s with
          | none => none
          | some poly => some (cols.push poly)) (some (#[] : Array Poly))
      match rowOpt with
      | none => none
      | some row => some (rows.push row)) (some (#[] : Array (Array Poly)))

/-- Bounded-fuel byte draw finding `j ≤ i` for FIPS 204 Algorithm 29 `SampleInBall`. -/
def sampleInBallDraw : Nat → XofState → Nat → Option (Nat × XofState)
  | 0, _, _ => none
  | fuel + 1, xof, i =>
    let (b, x1) := xof.nextByte
    if b.toNat ≤ i then some (b.toNat, x1) else sampleInBallDraw fuel x1 i

/-- FIPS 204 Algorithm 29 `SampleInBall(c̃)` returning a ternary polynomial in `Z_q`
    (with `-1` represented as `q - 1`). -/
def sampleInBall (cTilde : Bytes) (tau : Nat) : Option Poly :=
  let xof0 := XofState.initShake256 cTilde
  let (signBytes, xof1) := xof0.takeBytes 8
  let signs0 := (List.range 8).foldl (fun acc k =>
    acc + (signBytes[k]!.toNat) * (2 ^ (8 * k))) 0
  let step : Option (Poly × Nat × XofState) → Nat → Option (Poly × Nat × XofState)
    | none, _ => none
    | some (c, signs, xof), offset =>
      let i := (256 - tau) + offset
      match sampleInBallDraw defaultSampleFuel xof i with
      | none => none
      | some (j, xof') =>
        let cj := c[j]!
        let val := if signs % 2 = 1 then Ntt.q - 1 else 1
        let c1 := c.set! i cj
        let c2 := c1.set! j val
        some (c2, signs / 2, xof')
  match (List.range tau).foldl step (some (Ntt.zeroPoly, signs0, xof1)) with
  | none => none
  | some (c, _, _) => some c

/-- Convert a signed integer to its canonical residue in `[0, q)`. -/
def intToModQ (x : Int) : Nat :=
  let qI : Int := (Ntt.q : Int)
  (((x % qI) + qI) % qI).toNat

/-- FIPS 204 Algorithm 8 `ML-DSA.Verify_internal(pk, M', σ)`. -/
def verifyInternal (p : Params) (pkBytes msg sigBytes : Bytes) : Bool :=
  match decodePk p pkBytes, decodeSig p sigBytes with
  | some pk, some sig =>
    if !checkZBound p sig.z then
      false
    else
      match expandA p pk.rho, sampleInBall sig.cTilde p.tau with
      | some aHat, some c =>
        let tr := Keccak.shake256 pkBytes 64
        let mu := Keccak.shake256 (tr ++ msg) 64
        let cHat := Ntt.ntt c
        let zHat : Array Poly := sig.z.map fun poly => Ntt.ntt (poly.map intToModQ)
        let w1 : Array (Array Nat) := Array.ofFn (n := p.k) fun i =>
          let row := aHat[i.val]!
          let azHat := (List.range p.l).foldl (fun acc j =>
            Ntt.polyAdd acc (Ntt.multiplyNTTs row[j]! zHat[j]!)) Ntt.zeroPoly
          let t1Scaled := pk.t1[i.val]!.map fun coeff => (coeff * Rounding.twoPowD) % Ntt.q
          let ct1Hat := Ntt.multiplyNTTs cHat (Ntt.ntt t1Scaled)
          let wApprox := Ntt.invNtt (Ntt.polySub azHat ct1Hat)
          let hRow := sig.h[i.val]!
          Array.ofFn (n := 256) fun j =>
            Rounding.useHint hRow[j.val]! wApprox[j.val]! p.gamma2
        let cTildePrime := Keccak.shake256 (mu ++ w1Encode p w1) p.lambdaBytes
        sig.cTilde == cTildePrime
      | _, _ => false
  | _, _ => false

/-- FIPS 204 Algorithm 3 `ML-DSA.Verify(pk, M, σ, ctx)`. -/
def verify (p : Params) (pkBytes msg ctx sigBytes : Bytes) : Bool :=
  if ctx.length > 255 then
    false
  else
    let mPrime : Bytes := [0x00, UInt8.ofNat ctx.length] ++ ctx ++ msg
    verifyInternal p pkBytes mPrime sigBytes

end Spec.Fips204
