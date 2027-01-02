import Spec.Keccak

/-!
# FIPS 205 SLH-DSA Specification (All 12 Approved Parameter Sets)

Zero-dependency executable specification of FIPS 205 for all 12 shipped parameter sets
in `slh-dsa/src/hashes/{sha2,shake}.rs`:
- `SLH-DSA-SHA2-{128s,128f,192s,192f,256s,256f}`
- `SLH-DSA-SHAKE-{128s,128f,192s,192f,256s,256f}`

Includes self-contained SHA-256/SHA-512/HMAC/MGF1 (FIPS 180-4 / 198-1), delegates
SHAKE256 to `Spec.Keccak.shake256`, and implements WOTS+, XMSS, Hypertree, FORS,
strict byte decoders (`decodePk`, `decodeSig`), `verifyInternal`, and `verify`.
-/

namespace Spec.Fips205

abbrev Bytes := List UInt8

/-- FIPS 205 Algorithm 3 `toByte(x, n)`: `n`-byte big-endian encoding of `x`. -/
def toByte (x n : Nat) : Bytes :=
  (List.range n).map fun i => UInt8.ofNat ((x >>> (8 * (n - 1 - i))) % 256)

/-- FIPS 205 Algorithm 2 `toInt(X, n)`: big-endian unsigned integer decoding. -/
def toInt (x : Bytes) : Nat :=
  x.foldl (fun acc b => 256 * acc + b.toNat) 0

/-! ## Self-contained SHA-256 and HMAC-SHA-256 (FIPS 180-4 / 198-1) -/

namespace SHA256

abbrev Word := BitVec 32

def K : Array Word := #[
  0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32, 0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
  0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32, 0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
  0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32, 0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
  0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32, 0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
  0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32, 0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
  0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32, 0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
  0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32, 0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
  0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32, 0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32]

def H0 : Array Word := #[
  0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32,
  0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32]

def ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bsig0 (x : Word) : Word := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def bsig1 (x : Word) : Word := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def ssig0 (x : Word) : Word := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
def ssig1 (x : Word) : Word := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

def wordAt (b : Array UInt8) (i : Nat) : Word :=
  BitVec.ofNat 32
    (b[i]!.toNat * 16777216 + b[i + 1]!.toNat * 65536 + b[i + 2]!.toNat * 256 + b[i + 3]!.toNat)

def schedule (block : Array UInt8) (offset : Nat) : Array Word :=
  let init := Array.ofFn (n := 16) fun i => wordAt block (offset + 4 * i.val)
  (List.range 48).foldl (fun w _ =>
    let t := w.size
    w.push (ssig1 w[t - 2]! + w[t - 7]! + ssig0 w[t - 15]! + w[t - 16]!)) init

abbrev State := Word × Word × Word × Word × Word × Word × Word × Word

def round (w : Array Word) (s : State) (t : Nat) : State :=
  let (a, b, c, d, e, f, g, h) := s
  let t1 := h + bsig1 e + ch e f g + K[t]! + w[t]!
  let t2 := bsig0 a + maj a b c
  (t1 + t2, a, b, c, d + t1, e, f, g)

def compress (st : Array Word) (padded : Array UInt8) (offset : Nat) : Array Word :=
  let w := schedule padded offset
  let (a, b, c, d, e, f, g, h) :=
    (List.range 64).foldl (round w) (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
  #[st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h]

def pad (m : Bytes) : Bytes :=
  m ++ [0x80] ++ List.replicate ((119 - m.length % 64) % 64) 0 ++ toByte (8 * m.length) 8

def sha256 (m : Bytes) : Bytes :=
  let p := (pad m).toArray
  let st := (List.range (p.size / 64)).foldl (fun st k => compress st p (64 * k)) H0
  st.toList.flatMap fun w => toByte w.toNat 4

end SHA256

def sha256 (m : Bytes) : Bytes := SHA256.sha256 m

def hmacSha256 (key msg : Bytes) : Bytes :=
  let k := if key.length > 64 then sha256 key else key
  let k0 := k ++ List.replicate (64 - k.length) 0
  sha256 (k0.map (· ^^^ 0x5c) ++ sha256 (k0.map (· ^^^ 0x36) ++ msg))

/-! ## Self-contained SHA-512 and HMAC-SHA-512 (FIPS 180-4 / 198-1) -/

namespace SHA512

abbrev Word := BitVec 64

def K : Array Word := #[
  0x428a2f98d728ae22#64, 0x7137449123ef65cd#64, 0xb5c0fbcfec4d3b2f#64, 0xe9b5dba58189dbbc#64,
  0x3956c25bf348b538#64, 0x59f111f1b605d019#64, 0x923f82a4af194f9b#64, 0xab1c5ed5da6d8118#64,
  0xd807aa98a3030242#64, 0x12835b0145706fbe#64, 0x243185be4ee4b28c#64, 0x550c7dc3d5ffb4e2#64,
  0x72be5d74f27b896f#64, 0x80deb1fe3b1696b1#64, 0x9bdc06a725c71235#64, 0xc19bf174cf692694#64,
  0xe49b69c19ef14ad2#64, 0xefbe4786384f25e3#64, 0x0fc19dc68b8cd5b5#64, 0x240ca1cc77ac9c65#64,
  0x2de92c6f592b0275#64, 0x4a7484aa6ea6e483#64, 0x5cb0a9dcbd41fbd4#64, 0x76f988da831153b5#64,
  0x983e5152ee66dfab#64, 0xa831c66d2db43210#64, 0xb00327c898fb213f#64, 0xbf597fc7beef0ee4#64,
  0xc6e00bf33da88fc2#64, 0xd5a79147930aa725#64, 0x06ca6351e003826f#64, 0x142929670a0e6e70#64,
  0x27b70a8546d22ffc#64, 0x2e1b21385c26c926#64, 0x4d2c6dfc5ac42aed#64, 0x53380d139d95b3df#64,
  0x650a73548baf63de#64, 0x766a0abb3c77b2a8#64, 0x81c2c92e47edaee6#64, 0x92722c851482353b#64,
  0xa2bfe8a14cf10364#64, 0xa81a664bbc423001#64, 0xc24b8b70d0f89791#64, 0xc76c51a30654be30#64,
  0xd192e819d6ef5218#64, 0xd69906245565a910#64, 0xf40e35855771202a#64, 0x106aa07032bbd1b8#64,
  0x19a4c116b8d2d0c8#64, 0x1e376c085141ab53#64, 0x2748774cdf8eeb99#64, 0x34b0bcb5e19b48a8#64,
  0x391c0cb3c5c95a63#64, 0x4ed8aa4ae3418acb#64, 0x5b9cca4f7763e373#64, 0x682e6ff3d6b2b8a3#64,
  0x748f82ee5defb2fc#64, 0x78a5636f43172f60#64, 0x84c87814a1f0ab72#64, 0x8cc702081a6439ec#64,
  0x90befffa23631e28#64, 0xa4506cebde82bde9#64, 0xbef9a3f7b2c67915#64, 0xc67178f2e372532b#64,
  0xca273eceea26619c#64, 0xd186b8c721c0c207#64, 0xeada7dd6cde0eb1e#64, 0xf57d4f7fee6ed178#64,
  0x06f067aa72176fba#64, 0x0a637dc5a2c898a6#64, 0x113f9804bef90dae#64, 0x1b710b35131c471b#64,
  0x28db77f523047d84#64, 0x32caab7b40c72493#64, 0x3c9ebe0a15c9bebc#64, 0x431d67c49c100d4c#64,
  0x4cc5d4becb3e42b6#64, 0x597f299cfc657e2a#64, 0x5fcb6fab3ad6faec#64, 0x6c44198c4a475817#64]

def H0 : Array Word := #[
  0x6a09e667f3bcc908#64, 0xbb67ae8584caa73b#64, 0x3c6ef372fe94f82b#64, 0xa54ff53a5f1d36f1#64,
  0x510e527fade682d1#64, 0x9b05688c2b3e6c1f#64, 0x1f83d9abfb41bd6b#64, 0x5be0cd19137e2179#64]

def ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bsig0 (x : Word) : Word := x.rotateRight 28 ^^^ x.rotateRight 34 ^^^ x.rotateRight 39
def bsig1 (x : Word) : Word := x.rotateRight 14 ^^^ x.rotateRight 18 ^^^ x.rotateRight 41
def ssig0 (x : Word) : Word := x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)
def ssig1 (x : Word) : Word := x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)

def wordAt (b : Array UInt8) (i : Nat) : Word :=
  BitVec.ofNat 64
    (b[i]!.toNat * (2 ^ 56) + b[i + 1]!.toNat * (2 ^ 48) + b[i + 2]!.toNat * (2 ^ 40) +
     b[i + 3]!.toNat * (2 ^ 32) + b[i + 4]!.toNat * (2 ^ 24) + b[i + 5]!.toNat * (2 ^ 16) +
     b[i + 6]!.toNat * (2 ^ 8) + b[i + 7]!.toNat)

def schedule (block : Array UInt8) (offset : Nat) : Array Word :=
  let init := Array.ofFn (n := 16) fun i => wordAt block (offset + 8 * i.val)
  (List.range 64).foldl (fun w _ =>
    let t := w.size
    w.push (ssig1 w[t - 2]! + w[t - 7]! + ssig0 w[t - 15]! + w[t - 16]!)) init

abbrev State := Word × Word × Word × Word × Word × Word × Word × Word

def round (w : Array Word) (s : State) (t : Nat) : State :=
  let (a, b, c, d, e, f, g, h) := s
  let t1 := h + bsig1 e + ch e f g + K[t]! + w[t]!
  let t2 := bsig0 a + maj a b c
  (t1 + t2, a, b, c, d + t1, e, f, g)

def compress (st : Array Word) (padded : Array UInt8) (offset : Nat) : Array Word :=
  let w := schedule padded offset
  let (a, b, c, d, e, f, g, h) :=
    (List.range 80).foldl (round w) (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
  #[st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h]

def pad (m : Bytes) : Bytes :=
  m ++ [0x80] ++ List.replicate ((239 - m.length % 128) % 128) 0 ++ toByte (8 * m.length) 16

def sha512 (m : Bytes) : Bytes :=
  let p := (pad m).toArray
  let st := (List.range (p.size / 128)).foldl (fun st k => compress st p (128 * k)) H0
  st.toList.flatMap fun w => toByte w.toNat 8

end SHA512

def sha512 (m : Bytes) : Bytes := SHA512.sha512 m

def hmacSha512 (key msg : Bytes) : Bytes :=
  let k := if key.length > 128 then sha512 key else key
  let k0 := k ++ List.replicate (128 - k.length) 0
  sha512 (k0.map (· ^^^ 0x5c) ++ sha512 (k0.map (· ^^^ 0x36) ++ msg))

/-! ## Parameters (FIPS 205 §11, Table 2 — all 12 shipped parameter sets) -/

inductive HashFamily where
  | sha2
  | shake
  deriving Repr, DecidableEq

/-- A row of FIPS 205 Table 2. -/
structure Params where
  /-- Security parameter `n` (hash output length in bytes: 16, 24, or 32). -/
  n : Nat
  /-- Total hypertree height `h`. -/
  h : Nat
  /-- Number of hypertree layers `d`. -/
  d : Nat
  /-- Height of each XMSS tree `h' = h / d`. -/
  hp : Nat
  /-- FORS tree height `a`. -/
  a : Nat
  /-- Number of FORS trees `k`. -/
  k : Nat
  /-- Bits per WOTS+ digit `lg_w = 4`. -/
  lgw : Nat
  /-- Message digest length in bytes `m`. -/
  m : Nat
  /-- Underlying hash family (SHA-2 or SHAKE). -/
  family : HashFamily
  deriving Repr, DecidableEq

def sha2_128s  : Params := { n := 16, h := 63, d :=  7, hp := 9, a := 12, k := 14, lgw := 4, m := 30, family := .sha2 }
def sha2_128f  : Params := { n := 16, h := 66, d := 22, hp := 3, a :=  6, k := 33, lgw := 4, m := 34, family := .sha2 }
def sha2_192s  : Params := { n := 24, h := 63, d :=  7, hp := 9, a := 14, k := 17, lgw := 4, m := 39, family := .sha2 }
def sha2_192f  : Params := { n := 24, h := 66, d := 22, hp := 3, a :=  8, k := 33, lgw := 4, m := 42, family := .sha2 }
def sha2_256s  : Params := { n := 32, h := 64, d :=  8, hp := 8, a := 14, k := 22, lgw := 4, m := 47, family := .sha2 }
def sha2_256f  : Params := { n := 32, h := 68, d := 17, hp := 4, a :=  9, k := 35, lgw := 4, m := 49, family := .sha2 }

def shake_128s : Params := { sha2_128s with family := .shake }
def shake_128f : Params := { sha2_128f with family := .shake }
def shake_192s : Params := { sha2_192s with family := .shake }
def shake_192f : Params := { sha2_192f with family := .shake }
def shake_256s : Params := { sha2_256s with family := .shake }
def shake_256f : Params := { sha2_256f with family := .shake }

/-- All 12 approved FIPS 205 parameter sets shipped by `slh-dsa`. -/
def allParams : List Params :=
  [ sha2_128s, sha2_128f, sha2_192s, sha2_192f, sha2_256s, sha2_256f,
    shake_128s, shake_128f, shake_192s, shake_192f, shake_256s, shake_256f ]

namespace Params

def w (p : Params) : Nat := 2 ^ p.lgw
def len1 (p : Params) : Nat := (8 * p.n + p.lgw - 1) / p.lgw
def len2 (p : Params) : Nat := Nat.log2 (p.len1 * (p.w - 1)) / p.lgw + 1
def len (p : Params) : Nat := p.len1 + p.len2
def mdBytes (p : Params) : Nat := (p.k * p.a + 7) / 8
def treeBytes (p : Params) : Nat := (p.h - p.h / p.d + 7) / 8
def leafBytes (p : Params) : Nat := (p.h / p.d + 7) / 8
def xmssSigBytes (p : Params) : Nat := (p.len + p.hp) * p.n
def forsSigBytes (p : Params) : Nat := p.k * (1 + p.a) * p.n
def pkBytes (p : Params) : Nat := 2 * p.n
def skBytes (p : Params) : Nat := 4 * p.n
def sigBytes (p : Params) : Nat := (1 + p.k * (1 + p.a) + p.h + p.d * p.len) * p.n

end Params

/-! ## Byte & Base-`2^b` Helpers (FIPS 205 §4.4) -/

def base2bFill (x : Bytes) (b inp bits total : Nat) : Nat × Nat × Nat :=
  if bits < b then base2bFill x b (inp + 1) (bits + 8) ((total <<< 8) + x[inp]!.toNat)
  else (inp, bits, total)
termination_by b - bits

def base2bGo (x : Bytes) (b : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | out + 1, inp, bits, total =>
    let (inp, bits, total) := base2bFill x b inp bits total
    let bits := bits - b
    (total >>> bits) % 2 ^ b :: base2bGo x b out inp bits total

/-- FIPS 205 Algorithm 4 `base_2^b(X, b, out_len)`. -/
def base2b (x : Bytes) (b outLen : Nat) : List Nat :=
  base2bGo x b outLen 0 0 0

/-- The `i`-th `n`-byte block of a byte string. -/
def block (p : Params) (s : Bytes) (i : Nat) : Bytes :=
  (s.drop (i * p.n)).take p.n

/-! ## Addresses (FIPS 205 §4.2, §11.2) -/

structure Adrs where
  layer : Nat
  tree : Nat
  typ : Nat
  keypair : Nat
  word2 : Nat
  word3 : Nat
  deriving Repr, DecidableEq

def WOTS_HASH  : Nat := 0
def WOTS_PK    : Nat := 1
def TREE       : Nat := 2
def FORS_TREE  : Nat := 3
def FORS_ROOTS : Nat := 4
def WOTS_PRF   : Nat := 5
def FORS_PRF   : Nat := 6

def Adrs.zero : Adrs := ⟨0, 0, 0, 0, 0, 0⟩

def Adrs.setTypeAndClear (x : Adrs) (t : Nat) : Adrs :=
  { x with typ := t, keypair := 0, word2 := 0, word3 := 0 }

/-- 32-byte FIPS 205 address `ADRS`. -/
def Adrs.bytes (x : Adrs) : Bytes :=
  toByte x.layer 4 ++ toByte x.tree 12 ++ toByte x.typ 4 ++
    toByte x.keypair 4 ++ toByte x.word2 4 ++ toByte x.word3 4

/-- 22-byte compressed address `ADRS^c` used by the SHA-2 parameter sets. -/
def Adrs.compress (x : Adrs) : Bytes :=
  let b := x.bytes
  [b[3]!] ++ (b.drop 8).take 8 ++ [b[19]!] ++ (b.drop 20).take 12

/-! ## Tweakable Hash Functions (FIPS 205 §11.1, §11.2) -/

def F (p : Params) (pkSeed : Bytes) (adrs : Adrs) (msg : Bytes) : Bytes :=
  match p.family with
  | .shake => Spec.Keccak.shake256 (pkSeed ++ adrs.bytes ++ msg) p.n
  | .sha2  => (sha256 (pkSeed ++ toByte 0 (64 - p.n) ++ adrs.compress ++ msg)).take p.n

def PRF (p : Params) (pkSeed skSeed : Bytes) (adrs : Adrs) : Bytes :=
  match p.family with
  | .shake => Spec.Keccak.shake256 (pkSeed ++ adrs.bytes ++ skSeed) p.n
  | .sha2  => (sha256 (pkSeed ++ toByte 0 (64 - p.n) ++ adrs.compress ++ skSeed)).take p.n

def H (p : Params) (pkSeed : Bytes) (adrs : Adrs) (msg : Bytes) : Bytes :=
  match p.family with
  | .shake => Spec.Keccak.shake256 (pkSeed ++ adrs.bytes ++ msg) p.n
  | .sha2  =>
    if p.n = 16 then (sha256 (pkSeed ++ toByte 0 (64 - p.n) ++ adrs.compress ++ msg)).take p.n
    else (sha512 (pkSeed ++ toByte 0 (128 - p.n) ++ adrs.compress ++ msg)).take p.n

def T (p : Params) (pkSeed : Bytes) (adrs : Adrs) (msg : Bytes) : Bytes :=
  H p pkSeed adrs msg

def PRFmsg (p : Params) (skPrf optRand msg : Bytes) : Bytes :=
  match p.family with
  | .shake => Spec.Keccak.shake256 (skPrf ++ optRand ++ msg) p.n
  | .sha2  =>
    if p.n = 16 then (hmacSha256 skPrf (optRand ++ msg)).take p.n
    else (hmacSha512 skPrf (optRand ++ msg)).take p.n

def mgf1 (hash : Bytes → Bytes) (hLen : Nat) (seed : Bytes) (l : Nat) : Bytes :=
  ((List.range ((l + hLen - 1) / hLen)).flatMap fun c => hash (seed ++ toByte c 4)).take l

def Hmsg (p : Params) (r pkSeed pkRoot msg : Bytes) : Bytes :=
  match p.family with
  | .shake => Spec.Keccak.shake256 (r ++ pkSeed ++ pkRoot ++ msg) p.m
  | .sha2  =>
    if p.n = 16 then mgf1 sha256 32 (r ++ pkSeed ++ sha256 (r ++ pkSeed ++ pkRoot ++ msg)) p.m
    else mgf1 sha512 64 (r ++ pkSeed ++ sha512 (r ++ pkSeed ++ pkRoot ++ msg)) p.m

/-! ## WOTS+, XMSS, Hypertree, and FORS (FIPS 205 §§5–8) -/

/-- FIPS 205 Algorithm 5 `chain`. -/
def chain (p : Params) (x : Bytes) (i s : Nat) (pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  (List.range s).foldl (fun tmp j => F p pkSeed { adrs with word3 := i + j } tmp) x

/-- Message + checksum base-`w` digits for WOTS+. -/
def wotsDigits (p : Params) (msg : Bytes) : List Nat :=
  let digits := base2b msg p.lgw p.len1
  let csum := digits.foldl (fun c x => c + (p.w - 1 - x)) 0
  let csum := csum <<< ((8 - ((p.len2 * p.lgw) % 8)) % 8)
  digits ++ base2b (toByte csum ((p.len2 * p.lgw + 7) / 8)) p.lgw p.len2

def wotsPkAdrs (adrs : Adrs) : Adrs :=
  { adrs.setTypeAndClear WOTS_PK with keypair := adrs.keypair }

/-- FIPS 205 Algorithm 8 `wots_pkFromSig`. -/
def wotsPkFromSig (p : Params) (sig msg pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  let digits := wotsDigits p msg
  let tmp := (List.range p.len).flatMap fun i =>
    chain p (block p sig i) digits[i]! (p.w - 1 - digits[i]!) pkSeed { adrs with word2 := i }
  T p pkSeed (wotsPkAdrs adrs) tmp

/-- Climb a Merkle authentication path of height `height`. -/
def climb (p : Params) (node : Bytes) (idx treeIdx : Nat) (auth : Bytes) (height : Nat)
    (pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  ((List.range height).foldl (fun (st : Bytes × Nat) j =>
    let (node, ti) := st
    if (idx / 2 ^ j) % 2 = 0 then
      let ti := ti / 2
      (H p pkSeed { adrs with word2 := j + 1, word3 := ti } (node ++ block p auth j), ti)
    else
      let ti := (ti - 1) / 2
      (H p pkSeed { adrs with word2 := j + 1, word3 := ti } (block p auth j ++ node), ti))
    (node, treeIdx)).1

/-- FIPS 205 Algorithm 11 `xmss_pkFromSig`. -/
def xmssPkFromSig (p : Params) (idx : Nat) (sig msg pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  let wsig := sig.take (p.len * p.n)
  let auth := (sig.drop (p.len * p.n)).take (p.hp * p.n)
  let node := wotsPkFromSig p wsig msg pkSeed { adrs.setTypeAndClear WOTS_HASH with keypair := idx }
  climb p node idx idx auth p.hp pkSeed (adrs.setTypeAndClear TREE)

/-- FIPS 205 Algorithm 13 `ht_verify`. -/
def htVerify (p : Params) (msg sig pkSeed : Bytes) (idxTree idxLeaf : Nat) (pkRoot : Bytes) : Bool :=
  let (node, _, _) := (List.range p.d).foldl (fun (st : Bytes × Nat × Nat) j =>
    let (node, tree, leaf) := st
    let adrs := { Adrs.zero with layer := j, tree := tree }
    let s := (sig.drop (j * p.xmssSigBytes)).take p.xmssSigBytes
    (xmssPkFromSig p leaf s node pkSeed adrs, tree >>> p.hp, tree % 2 ^ p.hp))
    (msg, idxTree, idxLeaf)
  node == pkRoot

/-- FIPS 205 Algorithm 17 `fors_pkFromSig`. -/
def forsPkFromSig (p : Params) (sig md pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  let indices := base2b md p.a p.k
  let roots := (List.range p.k).flatMap fun i =>
    let sk := block p sig (i * (p.a + 1))
    let leaf := i * 2 ^ p.a + indices[i]!
    let node := F p pkSeed { adrs with word2 := 0, word3 := leaf } sk
    let auth := (sig.drop ((i * (p.a + 1) + 1) * p.n)).take (p.a * p.n)
    climb p node indices[i]! leaf auth p.a pkSeed adrs
  T p pkSeed { adrs.setTypeAndClear FORS_ROOTS with keypair := adrs.keypair } roots

/-! ## Strict Wire Decoders and Verification (FIPS 205 §§9–10) -/

/-- Decoded SLH-DSA public key: `PK.seed ‖ PK.root` (`2n` bytes). -/
structure PublicKey where
  pkSeed : Bytes
  pkRoot : Bytes
  deriving Repr, DecidableEq

/-- Decoded SLH-DSA signature: `R ‖ SIG_FORS ‖ SIG_HT` (`p.sigBytes` bytes). -/
structure Signature where
  randomizer : Bytes
  forsSig : Bytes
  htSig : Bytes
  deriving Repr, DecidableEq

/-- Strict canonical SLH-DSA public key decoder: enforces exact byte length `2n`. -/
def decodePk (p : Params) (bytes : Bytes) : Option PublicKey :=
  if bytes.length ≠ p.pkBytes then
    none
  else
    some { pkSeed := bytes.take p.n, pkRoot := bytes.drop p.n }

/-- Strict canonical SLH-DSA signature decoder: enforces exact byte length `p.sigBytes`. -/
def decodeSig (p : Params) (bytes : Bytes) : Option Signature :=
  if bytes.length ≠ p.sigBytes then
    none
  else
    let r := bytes.take p.n
    let sigFors := (bytes.drop p.n).take p.forsSigBytes
    let sigHt := bytes.drop (p.n + p.forsSigBytes)
    some { randomizer := r, forsSig := sigFors, htSig := sigHt }

def digestTree (p : Params) (digest : Bytes) : Nat :=
  toInt ((digest.drop p.mdBytes).take p.treeBytes) % 2 ^ (p.h - p.h / p.d)

def digestLeaf (p : Params) (digest : Bytes) : Nat :=
  toInt ((digest.drop (p.mdBytes + p.treeBytes)).take p.leafBytes) % 2 ^ (p.h / p.d)

/-- FIPS 205 Algorithm 20 `slh_verify_internal(M', SIG, PK)` with strict byte-length checks. -/
def verifyInternal (p : Params) (pkBytes msg sigBytes : Bytes) : Bool :=
  match decodePk p pkBytes, decodeSig p sigBytes with
  | some pk, some sig =>
    let digest := Hmsg p sig.randomizer pk.pkSeed pk.pkRoot msg
    let md := digest.take p.mdBytes
    let idxTree := digestTree p digest
    let idxLeaf := digestLeaf p digest
    let adrs := { { Adrs.zero with tree := idxTree }.setTypeAndClear FORS_TREE with keypair := idxLeaf }
    let pkFors := forsPkFromSig p sig.forsSig md pk.pkSeed adrs
    htVerify p pkFors sig.htSig pk.pkSeed idxTree idxLeaf pk.pkRoot
  | _, _ => false

/-- FIPS 205 Algorithm 24 `slh_verify(M, SIG, ctx, PK)`. -/
def verify (p : Params) (pkBytes msg ctx sigBytes : Bytes) : Bool :=
  if ctx.length > 255 then
    false
  else
    let mPrime : Bytes := [0x00, UInt8.ofNat ctx.length] ++ ctx ++ msg
    verifyInternal p pkBytes mPrime sigBytes

/-! ## Key Generation and Signing (FIPS 205 Sections 5-10)

Executable signing-side algorithms (Algorithms 6, 7, 9, 10, 12, 14, 15, 16, 18, 19, 22). Each
function mirrors the corresponding FIPS 205 algorithm; addresses are built with the same Adrs
field conventions as the verification side above (word2 = chain address / tree height,
word3 = hash address / tree index). -/

/-- Sibling index (t XOR 1) of a Merkle node (FIPS 205 Algorithm 10 line 2, Algorithm 16 line 5). -/
def sibling (t : Nat) : Nat := if t % 2 = 0 then t + 1 else t - 1

/-- WOTS+ PRF address: skADRS.setTypeAndClear(WOTS_PRF), keeping the key-pair address. -/
def wotsPrfAdrs (adrs : Adrs) : Adrs :=
  { adrs.setTypeAndClear WOTS_PRF with keypair := adrs.keypair }

/-- WOTS+ secret value for chain i (FIPS 205 Algorithm 6 lines 5-7). -/
def wotsSk (p : Params) (skSeed pkSeed : Bytes) (adrs : Adrs) (i : Nat) : Bytes :=
  PRF p pkSeed skSeed { wotsPrfAdrs adrs with word2 := i }

/-- FIPS 205 Algorithm 6 wots_pkGen(SK.seed, PK.seed, ADRS). -/
def wotsPkGen (p : Params) (skSeed pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  let tmp := (List.range p.len).flatMap fun i =>
    chain p (wotsSk p skSeed pkSeed adrs i) 0 (p.w - 1) pkSeed { adrs with word2 := i }
  T p pkSeed (wotsPkAdrs adrs) tmp

/-- FIPS 205 Algorithm 7 wots_sign(M, SK.seed, PK.seed, ADRS). -/
def wotsSign (p : Params) (msg skSeed pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  let digits := wotsDigits p msg
  (List.range p.len).flatMap fun i =>
    chain p (wotsSk p skSeed pkSeed adrs i) 0 digits[i]! pkSeed { adrs with word2 := i }

/-- WOTS+ hash address for key pair i of an XMSS tree. -/
def wotsLeafAdrs (adrs : Adrs) (i : Nat) : Adrs :=
  { adrs.setTypeAndClear WOTS_HASH with keypair := i }

/-- FIPS 205 Algorithm 9 xmss_node(SK.seed, i, z, PK.seed, ADRS). -/
def xmssNode (p : Params) (skSeed : Bytes) (i z : Nat) (pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  match z with
  | 0 => wotsPkGen p skSeed pkSeed (wotsLeafAdrs adrs i)
  | z + 1 =>
    H p pkSeed { adrs.setTypeAndClear TREE with word2 := z + 1, word3 := i }
      (xmssNode p skSeed (2 * i) z pkSeed adrs ++ xmssNode p skSeed (2 * i + 1) z pkSeed adrs)

/-- XMSS authentication path AUTH (FIPS 205 Algorithm 10 lines 1-4). -/
def xmssAuth (p : Params) (skSeed : Bytes) (idx : Nat) (pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  (List.range p.hp).flatMap fun j => xmssNode p skSeed (sibling (idx / 2 ^ j)) j pkSeed adrs

/-- FIPS 205 Algorithm 10 xmss_sign(M, SK.seed, idx, PK.seed, ADRS): SIG || AUTH. -/
def xmssSign (p : Params) (msg skSeed : Bytes) (idx : Nat) (pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  wotsSign p msg skSeed pkSeed (wotsLeafAdrs adrs idx) ++ xmssAuth p skSeed idx pkSeed adrs

/-- One layer of FIPS 205 Algorithm 12: sign node with XMSS tree (layer j, tree), then
recompute that tree's root from the signature (xmss_pkFromSig) as the next layer's message. -/
def htStep (p : Params) (skSeed pkSeed : Bytes) (st : Bytes × Bytes × Nat × Nat) (j : Nat) :
    Bytes × Bytes × Nat × Nat :=
  let adrs := { Adrs.zero with layer := j, tree := st.2.2.1 }
  let s := xmssSign p st.2.1 skSeed st.2.2.2 pkSeed adrs
  (st.1 ++ s, xmssPkFromSig p st.2.2.2 s st.2.1 pkSeed adrs, st.2.2.1 >>> p.hp, st.2.2.1 % 2 ^ p.hp)

/-- FIPS 205 Algorithm 12 ht_sign(M, SK.seed, PK.seed, idx_tree, idx_leaf). -/
def htSign (p : Params) (msg skSeed pkSeed : Bytes) (idxTree idxLeaf : Nat) : Bytes :=
  ((List.range p.d).foldl (htStep p skSeed pkSeed) ([], msg, idxTree, idxLeaf)).1

/-- FIPS 205 Algorithm 14 fors_skGen(SK.seed, PK.seed, ADRS, idx). -/
def forsSkGen (p : Params) (skSeed pkSeed : Bytes) (adrs : Adrs) (idx : Nat) : Bytes :=
  PRF p pkSeed skSeed { adrs.setTypeAndClear FORS_PRF with keypair := adrs.keypair, word3 := idx }

/-- FIPS 205 Algorithm 15 fors_node(SK.seed, i, z, PK.seed, ADRS). -/
def forsNode (p : Params) (skSeed : Bytes) (i z : Nat) (pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  match z with
  | 0 => F p pkSeed { adrs with word2 := 0, word3 := i } (forsSkGen p skSeed pkSeed adrs i)
  | z + 1 =>
    H p pkSeed { adrs with word2 := z + 1, word3 := i }
      (forsNode p skSeed (2 * i) z pkSeed adrs ++ forsNode p skSeed (2 * i + 1) z pkSeed adrs)

/-- FORS authentication path for tree i and leaf idx (FIPS 205 Algorithm 16 lines 4-7). -/
def forsAuth (p : Params) (skSeed : Bytes) (i idx : Nat) (pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  (List.range p.a).flatMap fun j =>
    forsNode p skSeed (i * 2 ^ (p.a - j) + sibling (idx / 2 ^ j)) j pkSeed adrs

/-- FIPS 205 Algorithm 16 fors_sign(md, SK.seed, PK.seed, ADRS). -/
def forsSign (p : Params) (md skSeed pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  let indices := base2b md p.a p.k
  (List.range p.k).flatMap fun i =>
    forsSkGen p skSeed pkSeed adrs (i * 2 ^ p.a + indices[i]!) ++
      forsAuth p skSeed i indices[i]! pkSeed adrs

/-- FORS public key computed directly from the k FORS tree roots. -/
def forsPkGen (p : Params) (skSeed pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  T p pkSeed { adrs.setTypeAndClear FORS_ROOTS with keypair := adrs.keypair }
    ((List.range p.k).flatMap fun i => forsNode p skSeed i p.a pkSeed adrs)

/-- Decoded SLH-DSA secret key (SK.seed, SK.prf, PK.seed, PK.root). -/
structure SecretKey where
  skSeed : Bytes
  skPrf : Bytes
  pkSeed : Bytes
  pkRoot : Bytes
  deriving Repr, DecidableEq

/-- Public-key byte encoding PK.seed || PK.root (FIPS 205 Section 9.1). -/
def encodePk (pk : PublicKey) : Bytes := pk.pkSeed ++ pk.pkRoot

/-- Secret-key byte encoding SK.seed || SK.prf || PK.seed || PK.root (FIPS 205 Section 9.1). -/
def encodeSk (sk : SecretKey) : Bytes := sk.skSeed ++ sk.skPrf ++ sk.pkSeed ++ sk.pkRoot

/-- Split a 4n-byte secret key into its four n-byte components (no length check). -/
def skParts (p : Params) (bytes : Bytes) : SecretKey :=
  { skSeed := bytes.take p.n, skPrf := (bytes.drop p.n).take p.n,
    pkSeed := (bytes.drop (2 * p.n)).take p.n, pkRoot := bytes.drop (3 * p.n) }

/-- Strict canonical secret-key decoder: enforces exact byte length 4n. -/
def decodeSk (p : Params) (bytes : Bytes) : Option SecretKey :=
  if bytes.length ≠ p.skBytes then none else some (skParts p bytes)

/-- Signature byte encoding R || SIG_FORS || SIG_HT (FIPS 205 Section 9.2). -/
def encodeSig (sig : Signature) : Bytes := sig.randomizer ++ sig.forsSig ++ sig.htSig

/-- FIPS 205 Algorithm 18 slh_keygen_internal(SK.seed, SK.prf, PK.seed), returning the
encoded (SK, PK). -/
def keyGenInternal (p : Params) (skSeed skPrf pkSeed : Bytes) : Bytes × Bytes :=
  let pkRoot := xmssNode p skSeed 0 p.hp pkSeed { Adrs.zero with layer := p.d - 1 }
  (encodeSk { skSeed, skPrf, pkSeed, pkRoot }, encodePk { pkSeed, pkRoot })

/-- FIPS 205 Algorithm 19 slh_sign_internal(M, SK, addrnd) (optRand is addrnd, or PK.seed
for the deterministic variant). -/
def signInternal (p : Params) (skBytes msg optRand : Bytes) : Bytes :=
  let sk := skParts p skBytes
  let r := PRFmsg p sk.skPrf optRand msg
  let digest := Hmsg p r sk.pkSeed sk.pkRoot msg
  let md := digest.take p.mdBytes
  let idxTree := digestTree p digest
  let idxLeaf := digestLeaf p digest
  let adrs := { { Adrs.zero with tree := idxTree }.setTypeAndClear FORS_TREE with keypair := idxLeaf }
  let sigFors := forsSign p md sk.skSeed sk.pkSeed adrs
  let pkFors := forsPkFromSig p sigFors md sk.pkSeed adrs
  let sigHt := htSign p pkFors sk.skSeed sk.pkSeed idxTree idxLeaf
  encodeSig { randomizer := r, forsSig := sigFors, htSig := sigHt }

/-- Deterministic FIPS 205 signing: addrnd := PK.seed. -/
def signInternalDet (p : Params) (skBytes msg : Bytes) : Bytes :=
  signInternal p skBytes msg (skParts p skBytes).pkSeed

/-- FIPS 205 Algorithm 22 slh_sign(M, ctx, SK) (pure, with explicit addrnd). -/
def sign (p : Params) (skBytes msg ctx optRand : Bytes) : Option Bytes :=
  if ctx.length > 255 then
    none
  else
    let mPrime : Bytes := [0x00, UInt8.ofNat ctx.length] ++ ctx ++ msg
    some (signInternal p skBytes mPrime optRand)

end Spec.Fips205
