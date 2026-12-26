module
public import LatticeCrypto.MLDSA.Concrete.Pure
public import LatticeCrypto.MLDSA.Concrete.Sampling
import all LatticeCrypto.MLDSA.Concrete.Sampling

/-!
# VCVio Sampling Bridge

Exposes public characterizations of VCVio's private `sampleInBallLoop` /
`sampleInBallFindChosen` and `rejUniformCoeffs` helpers inside
`LatticeCrypto.MLDSA.Concrete.Sampling`, without modifying VCVio.
-/

public section

namespace MlDsaExtracted.VcvioSamplingBridge

open MLDSA MLDSA.Concrete

/-! ## SampleInBall bridge -/

/-- Public copy of VCVio's `sampleInBallFindChosen`. -/
def vcvioFindChosen (stream : ByteArray) (i : Nat) : Nat → Nat → Nat × Nat
  | 0, pos => (0, pos)
  | fuel + 1, pos =>
    let b := (getByteD stream pos).toNat
    if b ≤ i then (b, pos + 1)
    else vcvioFindChosen stream i fuel (pos + 1)

/-- Public trace of VCVio's `sampleInBallStep`, returning `(out, pos, signIdx)`. -/
def vcvioSampleInBallStep (stream : ByteArray) (signs : Nat) (i : Nat)
    (out : Array Coeff) (pos signIdx : Nat) : Array Coeff × Nat × Nat :=
  let (chosen, pos) := vcvioFindChosen stream i stream.size pos
  let out := out.set! i (out.getD chosen 0)
  let sign := if ((signs / 2 ^ signIdx) % 2) = 0 then (1 : Coeff) else (-1 : Coeff)
  let out := out.set! chosen sign
  (out, pos, signIdx + 1)

/-- Public trace of VCVio's `sampleInBallLoop`, also returning the final byte offset `pos`. -/
def vcvioSampleInBallTrace (stream : ByteArray) (signs hi : Nat) :
    Nat → Nat → Array Coeff → Nat → Nat → Array Coeff × Nat
  | 0, _, out, pos, _ => (out, pos)
  | fuel + 1, i, out, pos, signIdx =>
    if i < hi then
      let (out, pos, signIdx) := vcvioSampleInBallStep stream signs i out pos signIdx
      vcvioSampleInBallTrace stream signs hi fuel (i + 1) out pos signIdx
    else
      (out, pos)

/-- The 64-bit little-endian sign word extracted from bytes `0..8` of `stream`. -/
def vcvioSampleInBallSigns (stream : ByteArray) : Nat :=
  (List.range 8).foldl (fun acc i => acc + (getByteD stream i).toNat * 2 ^ (8 * i)) 0

/-- Stream-sufficiency predicate for VCVio's 4096-byte `sampleInBall` prefix:
    all 49 rejection-sampling iterations complete within the first 4096 bytes of SHAKE256. -/
def sampleInBallWithin4096 (seed : CommitHashBytes mldsa65) : Prop :=
  let stream := VCVio.Algorithms.Keccak.shake256 (vectorToByteArray seed) 4096
  let signs := vcvioSampleInBallSigns stream
  (vcvioSampleInBallTrace stream signs ringDegree mldsa65.tau (ringDegree - mldsa65.tau)
    (Array.replicate ringDegree 0) 8 0).2 ≤ 4096

private theorem vcvioFindChosen_eq (stream : ByteArray) (i fuel pos : Nat) :
    vcvioFindChosen stream i fuel pos =
      MLDSA.Concrete.Shake.sampleInBallFindChosen stream i fuel pos := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ f ih =>
    unfold vcvioFindChosen MLDSA.Concrete.Shake.sampleInBallFindChosen
    dsimp only
    split
    · rfl
    · exact ih (pos + 1)

private theorem vcvioSampleInBallStep_eq (stream : ByteArray) (signs i : Nat)
    (out : Array Coeff) (pos signIdx : Nat) :
    vcvioSampleInBallStep stream signs i out pos signIdx =
      MLDSA.Concrete.Shake.sampleInBallStep stream signs i out pos signIdx := by
  unfold vcvioSampleInBallStep MLDSA.Concrete.Shake.sampleInBallStep
  rw [vcvioFindChosen_eq]

private theorem vcvioSampleInBallTrace_fst_eq (stream : ByteArray) (signs hi fuel i : Nat)
    (out : Array Coeff) (pos signIdx : Nat) :
    (vcvioSampleInBallTrace stream signs hi fuel i out pos signIdx).1 =
      MLDSA.Concrete.Shake.sampleInBallLoop stream signs hi fuel i out pos signIdx := by
  induction fuel generalizing i out pos signIdx with
  | zero => rfl
  | succ f ih =>
    unfold vcvioSampleInBallTrace MLDSA.Concrete.Shake.sampleInBallLoop
    by_cases h : i < hi
    · simp only [h, ↓reduceIte]
      rw [vcvioSampleInBallStep_eq]
      exact ih _ _ _ _
    · simp only [h, ↓reduceIte]

private theorem signs_forIn_eq (stream : ByteArray) :
    (Id.run do
      let mut acc := 0
      for i in [0:8] do
        acc := acc + (getByteD stream i).toNat * 2 ^ (8 * i)
      return acc) = vcvioSampleInBallSigns stream := by
  have h1 : (Id.run do
      let mut acc := 0
      for i in [0:8] do
        acc := acc + (getByteD stream i).toNat * 2 ^ (8 * i)
      return acc) =
    (List.range' 0 8).foldl (fun acc i => acc + (getByteD stream i).toNat * 2 ^ (8 * i)) 0 := by
    change (forIn (m := Id) [0:8] (0 : Nat) fun i acc =>
      pure (ForInStep.yield (acc + (getByteD stream i).toNat * 2 ^ (8 * i)))) = _
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hgen : ∀ (f : Nat → Nat) (l : List Nat) (acc : Nat),
        (forIn (m := Id) l acc fun i a => pure (ForInStep.yield (a + f i))) =
        l.foldl (fun a i => a + f i) acc := by
      intro f l
      induction l with
      | nil => intro acc; rfl
      | cons x xs ih =>
        intro acc
        rw [List.forIn_cons]
        exact ih (acc + f x)
    exact hgen (fun i => (getByteD stream i).toNat * 2 ^ (8 * i)) _ 0
  rw [h1]
  unfold vcvioSampleInBallSigns
  have hreq : List.range' 0 8 = List.range 8 := by decide
  rw [hreq]

/-- Explicit characterization of `MLDSA.Concrete.pureShake.sampleInBall mldsa65 seed`. -/
theorem sampleInBall_eq_trace (seed : CommitHashBytes mldsa65) :
    MLDSA.Concrete.pureShake.sampleInBall mldsa65 seed =
      LatticeCrypto.Poly.ofPi fun i =>
        let stream := VCVio.Algorithms.Keccak.shake256 (vectorToByteArray seed) 4096
        let signs := vcvioSampleInBallSigns stream
        (vcvioSampleInBallTrace stream signs ringDegree mldsa65.tau (ringDegree - mldsa65.tau)
          (Array.replicate ringDegree 0) 8 0).1.getD i.val 0 := by
  unfold MLDSA.Concrete.Shake.sampleInBall MLDSA.Concrete.Shake.shake256Prefix MLDSA.Concrete.pureShake
  dsimp only
  rw [signs_forIn_eq, ← vcvioSampleInBallTrace_fst_eq]

private theorem le_bytes_step (b : Nat) (hb : b < 256) (rest : Nat) :
    (b + rest * 256) / 256 = rest ∧ (b + rest * 256) % 256 = b := by
  omega

/-- Bit `k < 64` of `vcvioSampleInBallSigns stream` equals bit `k % 8` of byte `k / 8`. -/
theorem vcvioSampleInBallSigns_bit (stream : ByteArray) (k : Nat) (hk : k < 64) :
    (vcvioSampleInBallSigns stream / 2 ^ k) % 2 =
      ((getByteD stream (k / 8)).toNat / 2 ^ (k % 8)) % 2 := by
  have hfold_byte : ∀ (n : Nat) (f : Nat → Nat), (∀ r, f r < 256) →
      ∀ j, j < n →
        ((List.range n).foldl (fun acc i => acc + f i * 256 ^ i) 0 / 256 ^ j) % 256 = f j := by
    intro n
    induction n with
    | zero => intro _ _ j hj; omega
    | succ m ih =>
      intro f hf j hj
      have hshift : (List.range (m + 1)).foldl (fun acc i => acc + f i * 256 ^ i) 0 =
          f 0 + ((List.range m).foldl (fun acc i => acc + f (i + 1) * 256 ^ i) 0) * 256 := by
        have hrec : ∀ (l : List Nat) (a : Nat),
            l.foldl (fun acc i => acc + f i * 256 ^ i) a =
              a + l.foldl (fun acc i => acc + f i * 256 ^ i) 0 := by
          intro l
          induction l with
          | nil => intro a; simp
          | cons x xs ihl =>
            intro a
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihl (a + f x * 256 ^ x), ihl (f x * 256 ^ x)]
            omega
        have hmap : ∀ (l : List Nat),
            (l.map (· + 1)).foldl (fun acc i => acc + f i * 256 ^ i) 0 =
              (l.foldl (fun acc i => acc + f (i + 1) * 256 ^ i) 0) * 256 := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ihl =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
            rw [hrec (xs.map (· + 1)) (f (x + 1) * 256 ^ (x + 1)), ihl]
            have hrec2 : ∀ (ls : List Nat) (a : Nat),
                ls.foldl (fun acc i => acc + f (i + 1) * 256 ^ i) a =
                  a + ls.foldl (fun acc i => acc + f (i + 1) * 256 ^ i) 0 := by
              intro ls
              induction ls with
              | nil => intro a; simp
              | cons y ys ihls =>
                intro a; simp only [List.foldl_cons, Nat.zero_add]
                rw [ihls (a + f (y + 1) * 256 ^ y), ihls (f (y + 1) * 256 ^ y)]; omega
            rw [hrec2 xs (f (x + 1) * 256 ^ x)]
            rw [Nat.pow_succ]; ring
        rw [List.range_succ_eq_map, List.foldl_cons, Nat.zero_add, Nat.pow_zero, Nat.mul_one,
            hrec (List.map (· + 1) (List.range m)) (f 0), hmap (List.range m)]
      rw [hshift]
      cases j with
      | zero =>
        rw [Nat.pow_zero, Nat.div_one]
        exact (le_bytes_step (f 0) (hf 0) _).2
      | succ j' =>
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, (le_bytes_step (f 0) (hf 0) _).1]
        exact ih (fun i => f (i + 1)) (fun i => hf (i + 1)) j' (by omega)
  have hbyte : ∀ j, j < 8 →
      (vcvioSampleInBallSigns stream / 2 ^ (8 * j)) % 256 = (getByteD stream j).toNat := by
    intro j hj
    have hpow : ∀ i, 2 ^ (8 * i) = 256 ^ i := by
      intro i; rw [Nat.pow_mul]
    unfold vcvioSampleInBallSigns
    simp only [hpow]
    exact hfold_byte 8 (fun r => (getByteD stream r).toNat) (fun r => (getByteD stream r).toBitVec.isLt) j hj
  have hdiv : ∀ n a b, n / 2 ^ (a + b) = (n / 2 ^ a) / 2 ^ b := by
    intro n a b; rw [Nat.pow_add, Nat.div_div_eq_div_mul]
  have hmod_div : ∀ n m, m < 8 → (n / 2 ^ m) % 2 = ((n % 256) / 2 ^ m) % 2 := by
    intro n m hm
    have h256 : 256 = 2 ^ m * (2 * 2 ^ (7 - m)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add, show m + (7 - m + 1) = 8 by omega]
    have h1 : n = n % 256 + (2 * 2 ^ (7 - m) * (n / 256)) * 2 ^ m := by
      calc n = n % 256 + 256 * (n / 256) := (Nat.mod_add_div n 256).symm
        _ = n % 256 + (2 * 2 ^ (7 - m) * (n / 256)) * 2 ^ m := by rw [h256]; ring
    conv_lhs => rw [h1]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos m)]
    rw [show 2 * 2 ^ (7 - m) * (n / 256) = 2 * (2 ^ (7 - m) * (n / 256)) by ring]
    rw [Nat.add_mul_mod_self_left]
  have hk_eq : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_lhs => rw [hk_eq, hdiv]
  rw [hmod_div _ (k % 8) (Nat.mod_lt k (by decide)), hbyte (k / 8) (by omega)]

/-! ## ExpandA / RejNTTPoly bridge -/

/-- Public copy of VCVio's `rejUniformCoeffsAux`. -/
def vcvioRejUniformAux (stream : ByteArray) : Nat → Array Coeff → Nat → Array Coeff
  | 0, coeffs, _ => coeffs
  | fuel + 1, coeffs, pos =>
    if coeffs.size < ringDegree ∧ pos + 3 ≤ stream.size then
      let b0 := (getByteD stream pos).toNat
      let b1 := (getByteD stream (pos + 1)).toNat
      let b2 := (getByteD stream (pos + 2)).toNat
      let t := (b0 + Nat.shiftLeft b1 8 + Nat.shiftLeft b2 16) &&& 0x7FFFFF
      let coeffs := if t < modulus then coeffs.push (t : Coeff) else coeffs
      vcvioRejUniformAux stream fuel coeffs (pos + 3)
    else
      coeffs

/-- Public copy of VCVio's `rejUniformCoeffs`. -/
def vcvioRejUniform (stream : ByteArray) : Array Coeff :=
  vcvioRejUniformAux stream stream.size (Array.mkEmpty ringDegree) 0

/-- Stream-sufficiency predicate for VCVio's 4096-byte `expandA` prefix:
    for every entry `(row, col) ∈ Fin 6 × Fin 5`, the first 4096 bytes of SHAKE128
    yield 256 accepted 23-bit coefficients `< q`. -/
def expandAWithin4096 (rho : Bytes 32) : Prop :=
  ∀ (row : Fin mldsa65.k) (col : Fin mldsa65.l),
    (vcvioRejUniform (VCVio.Algorithms.Keccak.shake128
      (vectorToByteArray rho ++ ByteArray.mk #[col.val.toUInt8, row.val.toUInt8]) 4096)).size = ringDegree

private theorem vcvioRejUniformAux_eq (stream : ByteArray) (fuel : Nat) (coeffs : Array Coeff) (pos : Nat) :
    vcvioRejUniformAux stream fuel coeffs pos =
      MLDSA.Concrete.Shake.rejUniformCoeffsAux stream fuel coeffs pos := by
  induction fuel generalizing coeffs pos with
  | zero => rfl
  | succ f ih =>
    unfold vcvioRejUniformAux MLDSA.Concrete.Shake.rejUniformCoeffsAux
    split
    · exact ih _ _
    · rfl

private theorem nonceLE_pair (row col : Nat) (_hrow : row < 256) (hcol : col < 256) :
    MLDSA.Concrete.Shake.nonceLE (row * 256 + col) = ByteArray.mk #[col.toUInt8, row.toUInt8] := by
  unfold MLDSA.Concrete.Shake.nonceLE
  have h1 : (row * 256 + col).toUInt8 = col.toUInt8 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [Nat.toUInt8, Nat.mod_eq_of_lt hcol]
  have h2 : (row * 256 + col) / 256 = row := by omega
  rw [h1, h2]

/-- Explicit characterization of `MLDSA.Concrete.pureShake.expandA rho mldsa65` entry `(row, col)`
    when the 4096-byte SHAKE128 stream suffices. -/
theorem expandA_get_eq (rho : Bytes 32) (row : Fin mldsa65.k) (col : Fin mldsa65.l)
    (hsuff : (vcvioRejUniform (VCVio.Algorithms.Keccak.shake128
      (vectorToByteArray rho ++ ByteArray.mk #[col.val.toUInt8, row.val.toUInt8]) 4096)).size = ringDegree) :
    ((MLDSA.Concrete.pureShake.expandA rho mldsa65).get row).get col =
      ⟨Vector.ofFn fun i =>
        (vcvioRejUniform (VCVio.Algorithms.Keccak.shake128
          (vectorToByteArray rho ++ ByteArray.mk #[col.val.toUInt8, row.val.toUInt8]) 4096)).getD i.val 0⟩ := by
  unfold MLDSA.Concrete.Shake.expandA MLDSA.Concrete.Shake.rejNTTPoly
    MLDSA.Concrete.Shake.requireFullUniformSample MLDSA.Concrete.Shake.rejUniformCoeffs
    MLDSA.Concrete.pureShake
  dsimp only
  rw [Vector.get_ofFn, Vector.get_ofFn]
  have hrow : row.val < 256 := lt_trans row.isLt (by decide)
  have hcol : col.val < 256 := lt_trans col.isLt (by decide)
  rw [nonceLE_pair row.val col.val hrow hcol]
  rw [← vcvioRejUniformAux_eq]
  simp only [vcvioRejUniform] at hsuff ⊢
  rw [dite_eq_left hsuff]

end MlDsaExtracted.VcvioSamplingBridge
