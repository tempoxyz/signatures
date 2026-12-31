/-!
# FIPS 204 ML-DSA Number Theoretic Transform (NTT)

Zero-dependency executable specification of FIPS 204 Algorithms 41 (`NTT`),
42 (`NTT⁻¹`), and 45 (`MultiplyNTTs`) over `Z_q` with `q = 8380417`, `n = 256`,
and primitive 512th root of unity `ζ = 1753`.
-/

namespace Spec.Ntt

/-- FIPS 204 prime modulus `q = 2^23 - 2^13 + 1 = 8380417`. -/
def q : Nat := 8380417

/-- FIPS 204 ring degree `n = 256`. -/
def n : Nat := 256

/-- Primitive 512th root of unity `ζ = 1753 mod q`. -/
def zeta : Nat := 1753

/-- Modular inverse `256⁻¹ mod q = 8347681`. -/
def nInv : Nat := 8347681

/-- 8-bit bit-reversal `BitRev_8(k)` (FIPS 204 §7.5). -/
def bitRev8 (k : Nat) : Nat :=
  ((k % 2) * 128) + (((k / 2) % 2) * 64) + (((k / 4) % 2) * 32) + (((k / 8) % 2) * 16) +
  (((k / 16) % 2) * 8) + (((k / 32) % 2) * 4) + (((k / 64) % 2) * 2) + ((k / 128) % 2)

/-- Modular exponentiation `base^exp mod q`. -/
def powModQ (base : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => (powModQ base e * base) % q

/-- Exact 256-entry FIPS 204 twiddle table: `zetas[k] = ζ^(BitRev_8(k)) mod q` for `k ∈ 0..255`. -/
def zetas : Array Nat := #[
        1, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987,
  7778734, 3542485, 2682288, 2129892, 3764867, 7375178,  557458, 7159240,
  5010068, 4317364, 2663378, 6705802, 4855975, 7946292,  676590, 7044481,
  5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733,
  3602218, 3182878, 2740543, 4793971, 5269599, 2101410, 3704823, 1159875,
   394148,  928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050,
  3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364,
  5483103, 3192354,  556856, 3870317, 2917338, 1853806, 3345963, 1858416,
  3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357,
  2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088,
  1528066,  482649, 1148858, 5418153, 7814814,  169688, 2462444, 5046034,
  4213992, 4892034, 1987814, 5183169, 1736313,  235407, 5130263, 3258457,
  5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354,
  7062739, 2461387, 3035980,  621164, 3901472, 7153756, 2925816, 3374250,
  1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254,
   348812, 8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507,
     1753, 6444997, 5720892, 6924527, 2660408, 6600190, 8321269, 2772600,
  1182243,   87208,  636927, 4415111, 4423672, 6084020, 5095502, 4663471,
  8352605,  822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952,
  6695264, 4969849, 2678278, 4611469, 4829411,  635956, 8129971, 5925040,
  4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961,
  3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190, 8368000,
  2998219,  141835, 8291116, 2513018, 7025525,  613238, 7070156, 6161950,
  7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452,
  6757063, 2105286, 6006015, 6346610,  586241, 7200804,  527981, 5637006,
  6903432, 1994046, 2491325, 6987258,  507927, 7192532, 7655613, 6545891,
  5346675, 8041997, 2647994, 3009748, 5767564, 4148469,  749577, 4357667,
  3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144,
  3994671, 8368538, 7009900, 3020393, 3363542,  214880,  545376, 7609976,
  3105558, 7277073,  508145, 7826699,  860144, 3430436,  140244, 6866265,
  6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710,
  8077412, 3531229, 4405932, 4606686, 1900052, 7598542, 1054478, 7648983
]

/-- Polynomial over `Z_q` represented as a 256-element array of canonical residues in `[0, q)`. -/
abbrev Poly := Array Nat

/-- Zero polynomial of length 256. -/
def zeroPoly : Poly := Array.replicate n 0

/-- Field addition modulo `q`. -/
def addModQ (a b : Nat) : Nat := (a + b) % q

/-- Field subtraction modulo `q`. -/
def subModQ (a b : Nat) : Nat := (a % q + q - b % q) % q

/-- Field multiplication modulo `q`. -/
def mulModQ (a b : Nat) : Nat := (a * b) % q

/-- Coefficientwise polynomial addition modulo `q`. -/
def polyAdd (f g : Poly) : Poly :=
  Array.ofFn (n := n) fun i => addModQ f[i.val]! g[i.val]!

/-- Coefficientwise polynomial subtraction modulo `q`. -/
def polySub (f g : Poly) : Poly :=
  Array.ofFn (n := n) fun i => subModQ f[i.val]! g[i.val]!

/-- FIPS 204 Algorithm 45 `MultiplyNTTs`: pointwise product in `T_q`. -/
def multiplyNTTs (a b : Poly) : Poly :=
  Array.ofFn (n := n) fun i => mulModQ a[i.val]! b[i.val]!

/-- Linear-time forward Cooley-Tukey butterfly pair on two half-blocks `lo` and `hi`. -/
def nttButterflyPair (z : Nat) : List Nat → List Nat → List Nat × List Nat
  | u :: us, v :: vs =>
    let t := (z * v) % q
    let (ls, hs) := nttButterflyPair z us vs
    ((u + t) % q :: ls, (u + q - t) % q :: hs)
  | _, _ => ([], [])

/-- Process `numBlocks` consecutive blocks of size `2 * len` for forward NTT layer `len`. -/
def nttLayerBlocks (len : Nat) : Nat → Nat → List Nat → List Nat × Nat
  | 0, m, _ => ([], m)
  | blk + 1, m, xs =>
    let m' := m + 1
    let z := zetas[m']!
    let (lo, rest1) := xs.splitAt len
    let (hi, rest2) := rest1.splitAt len
    let (lo', hi') := nttButterflyPair z lo hi
    let (tail, mFinal) := nttLayerBlocks len blk m' rest2
    (lo' ++ hi' ++ tail, mFinal)

/-- One full layer of FIPS 204 Algorithm 41 `NTT` for half-width `len`. -/
def nttLayer (st : List Nat × Nat) (len : Nat) : List Nat × Nat :=
  nttLayerBlocks len (n / (2 * len)) st.2 st.1

/-- FIPS 204 Algorithm 41 `NTT`: forward Number Theoretic Transform `R_q → T_q`. -/
def ntt (f : Poly) : Poly :=
  let init := (f.toList.take n).map (· % q)
  let padded := init ++ List.replicate (n - init.length) 0
  let layers : List Nat := [128, 64, 32, 16, 8, 4, 2, 1]
  Array.mk (layers.foldl nttLayer (padded, 0)).1

/-- Linear-time inverse Gentleman-Sande butterfly pair on two half-blocks `lo` and `hi`. -/
def invNttButterflyPair (negZ : Nat) : List Nat → List Nat → List Nat × List Nat
  | t :: ts, u :: us =>
    let (ls, hs) := invNttButterflyPair negZ ts us
    ((t + u) % q :: ls, (negZ * ((t + q - u) % q)) % q :: hs)
  | _, _ => ([], [])

/-- Process `numBlocks` consecutive blocks of size `2 * len` for inverse NTT layer `len`. -/
def invNttLayerBlocks (len : Nat) : Nat → Nat → List Nat → List Nat × Nat
  | 0, m, _ => ([], m)
  | blk + 1, m, xs =>
    let m' := m - 1
    let negZ := (q - zetas[m']!) % q
    let (lo, rest1) := xs.splitAt len
    let (hi, rest2) := rest1.splitAt len
    let (lo', hi') := invNttButterflyPair negZ lo hi
    let (tail, mFinal) := invNttLayerBlocks len blk m' rest2
    (lo' ++ hi' ++ tail, mFinal)

/-- One full layer of FIPS 204 Algorithm 42 `NTT⁻¹` for half-width `len`. -/
def invNttLayer (st : List Nat × Nat) (len : Nat) : List Nat × Nat :=
  invNttLayerBlocks len (n / (2 * len)) st.2 st.1

/-- FIPS 204 Algorithm 42 `NTT⁻¹`: inverse Number Theoretic Transform `T_q → R_q`. -/
def invNtt (fHat : Poly) : Poly :=
  let init := (fHat.toList.take n).map (· % q)
  let padded := init ++ List.replicate (n - init.length) 0
  let layers : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]
  let unscaled := (layers.foldl invNttLayer (padded, 256)).1
  Array.mk (unscaled.map fun x => (x * nInv) % q)

end Spec.Ntt
