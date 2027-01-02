import Spec.MlDsa.WitnessFastKeccak

/-!
# List and number versions of the ML-DSA algorithms, shaped for kernel reduction
-/

set_option maxRecDepth 10000
set_option autoImplicit false

namespace Spec.MlDsa.WitnessFast

open Spec.Keccak Spec.Fips204

noncomputable section

/-! ### Basic combinators -/

/-- Boolean branch through the recursor directly. -/
def bc {α : Type} (b : Bool) (t e : α) : α := Bool.rec e t b

/-- Evaluate a natural number to a literal before continuing. -/
def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k (Nat.succ n)) x

def hd (xs : List Nat) : Nat := List.rec 0 (fun x _ _ => x) xs
def tl {α : Type} (xs : List α) : List α := List.rec [] (fun _ t _ => t) xs

/-- Reverse accumulate. -/
def revF {α : Type} (xs : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α) (fun a => a) (fun x _ ih a => ih (x :: a)) xs

def dropF {α : Type} (n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun xs => xs) (fun _ ih xs => ih (tl xs)) n

def getF {α : Type} (d : α) (n : Nat) : List α → α :=
  Nat.rec (motive := fun _ => List α → α) (fun xs => List.rec d (fun x _ _ => x) xs)
    (fun _ ih xs => ih (tl xs)) n

def setF {α : Type} (n : Nat) : List α → α → List α :=
  Nat.rec (motive := fun _ => List α → α → List α)
    (fun xs v => List.rec [] (fun _ t _ => v :: t) xs)
    (fun _ ih xs v => List.rec [] (fun x t _ => x :: ih t v) xs) n

def mapF {α β : Type} (f : α → β) (xs : List α) : List β :=
  List.rec [] (fun x _ ih => f x :: ih) xs

/-- [g i, g (i+1), …] of length n. -/
def tabF {α : Type} (g : Nat → α) (n : Nat) : Nat → List α :=
  Nat.rec (motive := fun _ => Nat → List α) (fun _ => []) (fun _ ih i => g i :: ih (Nat.succ i)) n

/-- Option-valued tabulation. -/
def optTabF {α : Type} (g : Nat → Option α) (n : Nat) : Nat → List α → Option (List α) :=
  Nat.rec (motive := fun _ => Nat → List α → Option (List α)) (fun _ acc => some (revF acc []))
    (fun _ ih i acc => Option.rec none (fun x => ih (Nat.succ i) (x :: acc)) (g i)) n

/-- Coefficientwise binary operation on the first n entries (missing entries read as defaults). -/
def zipT {α β γ : Type} (da : α) (db : β) (op : α → β → γ) (n : Nat) : List α → List β → List γ :=
  Nat.rec (motive := fun _ => List α → List β → List γ) (fun _ _ => [])
    (fun _ ih xs ys =>
      List.rec (op da (List.rec db (fun y _ _ => y) ys) :: ih [] (tl ys))
        (fun x xs' _ => List.rec (op x db :: ih xs' []) (fun y ys' _ => op x y :: ih xs' ys') ys) xs) n

/-! ### Sponge on a 1600-bit number -/

/-- Absorb the n-byte number V at byte rate r (fuel in blocks), then pad and permute. -/
def absF (r : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun S _ _ => S)
    (fun _ ih S V n =>
      bc (Nat.ble r n)
        (force (kF (Nat.xor S (Nat.mod V (Nat.pow 256 r)))) fun S' =>
          ih S' (Nat.div V (Nat.pow 256 r)) (Nat.sub n r))
        (kF (Nat.xor (Nat.xor (Nat.xor S V) (Nat.mul 0x1f (Nat.pow 256 n)))
          (Nat.mul 0x80 (Nat.pow 256 (Nat.sub r 1)))))) fuel

/-- Squeeze n bytes as a little-endian number. -/
def sqF (r : Nat) (fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ ih S n =>
      bc (Nat.ble n r) (Nat.mod S (Nat.pow 256 n))
        (Nat.add (Nat.mod S (Nat.pow 256 r))
          (Nat.mul (Nat.pow 256 r) (force (kF S) fun S' => ih S' (Nat.sub n r))))) fuel

/-- Final sponge state after absorbing. -/
def initF (r V n : Nat) : Nat := absF r (Nat.succ n) 0 (Nat.mod V (Nat.pow 256 n)) n

/-- SHAKE256 with number input (n bytes) and number output (m bytes). -/
def shF (V n m : Nat) : Nat := force (initF 136 V n) fun S => sqF 136 (Nat.succ m) S m

/-! ### Samplers -/

def rejF (fuel : Nat) : Nat → Nat → Nat → Nat → List Nat → Option (List Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List Nat → Option (List Nat))
    (fun need _ _ _ acc => Nat.rec (some (revF acc [])) (fun _ _ => none) need)
    (fun _ ih need r S B acc =>
      Nat.rec (some (revF acc []))
        (fun m _ =>
          Nat.rec
            (force (kF S) fun S' =>
              (fun z => bc (Nat.ble z 8380416)
                (ih m 55 S' (Nat.div S' 16777216) (z :: acc))
                (ih (Nat.succ m) 55 S' (Nat.div S' 16777216) acc)) (Nat.mod S' 8388608))
            (fun r' _ =>
              (fun z => bc (Nat.ble z 8380416)
                (ih m r' S (Nat.div B 16777216) (z :: acc))
                (ih (Nat.succ m) r' S (Nat.div B 16777216) acc)) (Nat.mod B 8388608)) r)
        need) fuel

def rejNTTF (rho r s : Nat) : Option (List Nat) :=
  force (initF 168 (Nat.add rho (Nat.add (Nat.mul s (Nat.pow 256 32)) (Nat.mul r (Nat.pow 256 33)))) 34)
    fun S => rejF 65536 256 56 S S []

def expandAF (k l rho : Nat) : Option (List (List (List Nat))) :=
  optTabF (fun r => optTabF (fun s => rejNTTF rho r s) l 0 []) k 0 []

/-- Half-byte acceptance and value. -/
def halfOk (eta b : Nat) : Bool := bc (Nat.beq eta 2) (Nat.ble b 14) (bc (Nat.beq eta 4) (Nat.ble b 8) false)
def halfVal (eta b : Nat) : Nat :=
  bc (Nat.beq eta 2) (Nat.mod (Nat.sub 8380419 (Nat.mod b 5)) 8380417)
    (Nat.mod (Nat.sub 8380421 b) 8380417)

/-- Consume one byte z (two candidates). -/
def halfStep (eta z need : Nat) (acc : List Nat) (k : Nat → List Nat → Option (List Nat)) :
    Option (List Nat) :=
  (fun k2 : Nat → List Nat → Option (List Nat) =>
    bc (halfOk eta (Nat.mod z 16)) (k2 (Nat.pred need) (halfVal eta (Nat.mod z 16) :: acc)) (k2 need acc))
  (fun need acc =>
    bc (Nat.ble need 0) (k need acc)
      (bc (halfOk eta (Nat.div z 16)) (k (Nat.pred need) (halfVal eta (Nat.div z 16) :: acc)) (k need acc)))

def rejBF (eta fuel : Nat) : Nat → Nat → Nat → Nat → List Nat → Option (List Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List Nat → Option (List Nat))
    (fun need _ _ _ acc => Nat.rec (some (revF acc [])) (fun _ _ => none) need)
    (fun _ ih need r S B acc =>
      Nat.rec (some (revF acc []))
        (fun m _ =>
          Nat.rec
            (force (kF S) fun S' =>
              halfStep eta (Nat.mod S' 256) (Nat.succ m) acc fun need acc => ih need 135 S' (Nat.div S' 256) acc)
            (fun r' _ =>
              halfStep eta (Nat.mod B 256) (Nat.succ m) acc fun need acc => ih need r' S (Nat.div B 256) acc) r)
        need) fuel

/-- rho' is a 64-byte number, r a 2-byte nonce. -/
def rejBoundedF (eta rho' r : Nat) : Option (List Nat) :=
  force (initF 136 (Nat.add rho' (Nat.mul (Nat.mod r 65536) (Nat.pow 256 64))) 66)
    fun S => rejBF eta 65536 256 136 S S []

/-- Draw a byte ≤ i. -/
def drawF {α : Type} (fuel : Nat) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Option α) → Option α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Option α) → Option α)
    (fun _ _ _ _ _ => none)
    (fun _ ih r S B i k =>
      Nat.rec
        (force (kF S) fun S' =>
          (fun z => bc (Nat.ble z i) (k z 135 S' (Nat.div S' 256)) (ih 135 S' (Nat.div S' 256) i k)) (Nat.mod S' 256))
        (fun r' _ =>
          (fun z => bc (Nat.ble z i) (k z r' S (Nat.div B 256)) (ih r' S (Nat.div B 256) i k)) (Nat.mod B 256)) r)
    fuel

def ballF (n : Nat) : Nat → Nat → List Nat → Nat → Nat → Nat → Option (List Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat → Option (List Nat))
    (fun _ _ c _ _ _ => some c)
    (fun _ ih i signs c r S B =>
      drawF 65536 r S B i fun j r' S' B' =>
        ih (Nat.succ i) (Nat.div signs 2)
          (setF j (setF i c (getF 0 j c)) (bc (Nat.beq (Nat.mod signs 2) 1) 8380416 1)) r' S' B') n

def zeroF : List Nat := tabF (fun _ => 0) 256 0

def sampleBallF (ct n tau : Nat) : Option (List Nat) :=
  force (initF 136 ct n) fun S =>
    ballF tau (Nat.sub 256 tau) (Nat.mod S (Nat.pow 256 8)) zeroF 128 S (Nat.div S (Nat.pow 256 8))

/-! ### NTT -/

def loF (z n : Nat) : List Nat → List Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat → List Nat)
    (fun _ _ rest => rest)
    (fun _ ih xs hs rest =>
      List.rec [] (fun u us _ => List.rec [] (fun v vs _ =>
        Nat.mod (Nat.add u (Nat.mod (Nat.mul z v) 8380417)) 8380417 :: ih us vs rest) hs) xs) n

def hiF (z n : Nat) : List Nat → List Nat → (List Nat → List Nat) → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → (List Nat → List Nat) → List Nat)
    (fun _ hs k => k hs)
    (fun _ ih xs hs k =>
      List.rec [] (fun u us _ => List.rec [] (fun v vs _ =>
        Nat.mod (Nat.sub (Nat.add u 8380417) (Nat.mod (Nat.mul z v) 8380417)) 8380417 :: ih us vs k) hs) xs) n

def layerF (len blk : Nat) : List Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat) (fun _ _ => [])
    (fun _ ih zs xs =>
      (fun z hs => loF z len xs hs (hiF z len xs hs fun rest => ih (tl zs) rest)) (hd zs) (dropF len xs)) blk

def iloF (n : Nat) : List Nat → List Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat → List Nat)
    (fun _ _ rest => rest)
    (fun _ ih xs hs rest =>
      List.rec [] (fun t ts _ => List.rec [] (fun u us _ =>
        Nat.mod (Nat.add t u) 8380417 :: ih ts us rest) hs) xs) n

def ihiF (z n : Nat) : List Nat → List Nat → (List Nat → List Nat) → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → (List Nat → List Nat) → List Nat)
    (fun _ hs k => k hs)
    (fun _ ih xs hs k =>
      List.rec [] (fun t ts _ => List.rec [] (fun u us _ =>
        Nat.mod (Nat.mul z (Nat.mod (Nat.sub (Nat.add t 8380417) u) 8380417)) 8380417 :: ih ts us k) hs) xs) n

def ilayerF (len blk : Nat) : List Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat) (fun _ _ => [])
    (fun _ ih zs xs =>
      (fun hs => iloF len xs hs (ihiF (hd zs) len xs hs fun rest => ih (tl zs) rest)) (dropF len xs)) blk

/-- Exactly n reduced coefficients, zero padded. -/
def normF (n : Nat) : List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun _ ih xs => List.rec (0 :: ih []) (fun x xs' _ => Nat.mod x 8380417 :: ih xs') xs) n

def zL : List Nat := Array.rec (fun l => l) Spec.Ntt.zetas
def invZetasL : List Nat := revF (mapF (fun z => Nat.mod (Nat.sub 8380417 z) 8380417) zL) []

def nttF (f : List Nat) : List Nat :=
  layerF 1 128 (dropF 128 zL) (layerF 2 64 (dropF 64 zL) (layerF 4 32 (dropF 32 zL)
    (layerF 8 16 (dropF 16 zL) (layerF 16 8 (dropF 8 zL) (layerF 32 4 (dropF 4 zL)
      (layerF 64 2 (dropF 2 zL) (layerF 128 1 (dropF 1 zL) (normF 256 f))))))))

def inttF (f : List Nat) : List Nat :=
  mapF (fun x => Nat.mod (Nat.mul x 8347681) 8380417)
    (ilayerF 128 1 (dropF 254 invZetasL) (ilayerF 64 2 (dropF 252 invZetasL) (ilayerF 32 4 (dropF 248 invZetasL)
      (ilayerF 16 8 (dropF 240 invZetasL) (ilayerF 8 16 (dropF 224 invZetasL) (ilayerF 4 32 (dropF 192 invZetasL)
        (ilayerF 2 64 (dropF 128 invZetasL) (ilayerF 1 128 invZetasL (normF 256 f)))))))))

def addF (a b : List Nat) : List Nat := zipT 0 0 (fun x y => Nat.mod (Nat.add x y) 8380417) 256 a b
def subF (a b : List Nat) : List Nat :=
  zipT 0 0 (fun x y => Nat.mod (Nat.sub (Nat.add (Nat.mod x 8380417) 8380417) (Nat.mod y 8380417)) 8380417) 256 a b
def mulF (a b : List Nat) : List Nat := zipT 0 0 (fun x y => Nat.mod (Nat.mul x y) 8380417) 256 a b

/-- Σ_j row[j] ∘ v[j] over j = i, …, i+n-1 on top of acc. -/
def dotF (row v : List (List Nat)) (n : Nat) : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ acc => acc)
    (fun _ ih i acc => ih (Nat.succ i) (addF acc (mulF (getF [] i row) (getF [] i v)))) n

/-! ### Packing -/

/-- Little-endian base-M number from digits (reduced mod M). -/
def packF (M : Nat) (xs : List Nat) : Nat := List.rec 0 (fun c _ ih => Nat.add (Nat.mod c M) (Nat.mul M ih)) xs

/-- n base-M digits, mapped through f. -/
def unpF (M : Nat) (f : Nat → Nat) (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih V => f (Nat.mod V M) :: ih (Nat.div V M)) n

/-- 6-bit packing in groups of four. -/
def pack6F (n : Nat) : List Nat → Nat :=
  Nat.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun _ ih xs =>
      (fun x1 => (fun x2 => (fun x3 =>
        Nat.add (Nat.mod (Nat.add (Nat.add (Nat.add (hd xs) (Nat.mul (hd x1) 64)) (Nat.mul (hd x2) 4096))
          (Nat.mul (hd x3) 262144)) 16777216) (Nat.mul 16777216 (ih (tl x3)))) (tl x2)) (tl x1)) (tl xs)) n

def pack4F (n : Nat) : List Nat → Nat :=
  Nat.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun _ ih xs =>
      (fun x1 =>
        Nat.add (Nat.add (Nat.mod (hd xs) 16) (Nat.mul (Nat.mod (hd x1) 16) 16))
          (Nat.mul 256 (ih (tl x1)))) (tl xs)) n

/-- Per-polynomial number of the high-bits encoding. -/
def w1F (bits : Nat) (xs : List Nat) : Nat := bc (Nat.beq bits 6) (pack6F 64 xs) (pack4F 128 xs)

/-! ### Rounding on naturals -/

/-- g - (x mod± q), truncated at zero. -/
def cenSub (g x : Nat) : Nat :=
  (fun c => bc (Nat.ble c 4190208) (Nat.sub g c) (Nat.sub (Nat.add g 8380417) c)) (Nat.mod x 8380417)

def p2hi (x : Nat) : Nat :=
  (fun c => bc (Nat.ble (Nat.mod c 8192) 4096) (Nat.div c 8192) (Nat.succ (Nat.div c 8192))) (Nat.mod x 8380417)

def p2lo (x : Nat) : Nat :=
  (fun t => bc (Nat.ble t 4096) t (Nat.sub (Nat.add t 8380417) 8192)) (Nat.mod (Nat.mod x 8380417) 8192)

/-- HighBits. -/
def hbF (g x : Nat) : Nat :=
  (fun c => (fun r1 => bc (Nat.beq (Nat.mul (Nat.mul 2 g) r1) 8380416) 0 r1)
    (bc (Nat.ble (Nat.mod c (Nat.mul 2 g)) g) (Nat.div c (Nat.mul 2 g)) (Nat.succ (Nat.div c (Nat.mul 2 g)))))
  (Nat.mod x 8380417)

/-- |LowBits| < bd. -/
def lbOk (g bd x : Nat) : Bool :=
  (fun c => (fun t =>
    bc (Nat.ble t g)
      (bc (Nat.beq (Nat.mul (Nat.mul 2 g) (Nat.div c (Nat.mul 2 g))) 8380416)
        (Nat.ble (Nat.succ (bc (Nat.beq t 0) 1 (Nat.sub t 1))) bd) (Nat.ble (Nat.succ t) bd))
      (bc (Nat.beq (Nat.mul (Nat.mul 2 g) (Nat.succ (Nat.div c (Nat.mul 2 g)))) 8380416)
        (Nat.ble (Nat.succ (Nat.succ (Nat.sub (Nat.mul 2 g) t))) bd)
        (Nat.ble (Nat.succ (Nat.sub (Nat.mul 2 g) t)) bd))) (Nat.mod c (Nat.mul 2 g)))
  (Nat.mod x 8380417)

/-- |x mod± q| < bd. -/
def nmOk (bd x : Nat) : Bool :=
  (fun c => bc (Nat.ble c 4190208) (Nat.ble (Nat.succ c) bd) (Nat.ble (Nat.succ (Nat.sub 8380417 c)) bd))
  (Nat.mod x 8380417)

def allF {α : Type} (f : α → Bool) (xs : List α) : Bool := List.rec true (fun x _ ih => bc (f x) ih false) xs

def hintBit (g z r : Nat) : Bool :=
  bc (Nat.beq (hbF g r) (hbF g (Nat.mod (Nat.add r z) 8380417))) false true

/-- Number of hints in one row of n coefficients, on top of acc. -/
def hcF (g n : Nat) : List Nat → List Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → Nat → Nat) (fun _ _ acc => acc)
    (fun _ ih zs rs acc => ih (tl zs) (tl rs) (bc (hintBit g (hd zs) (hd rs)) (Nat.succ acc) acc)) n

/-- Accumulate f over i, …, i+n-1. -/
def sumF (f : Nat → Nat → Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc) (fun _ ih i acc => ih (Nat.succ i) (f i acc)) n

/-- Σ_{i<n} (g i mod M) M^i shifted. -/
def catF (M : Nat) (g : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih i => Nat.add (Nat.mod (g i) M) (Nat.mul M (ih (Nat.succ i)))) n

/-! ### Key generation -/

def negF (x : Nat) : Nat := Nat.mod (Nat.sub 8380417 (Nat.mod x 8380417)) 8380417

/-- NTT⁻¹(Â ∘ v̂). -/
def matF (p : Params) (aHat : List (List (List Nat))) (vh : List (List Nat)) : List (List Nat) :=
  tabF (fun i => inttF (dotF (getF [] i aHat) vh p.l 0 zeroF)) p.k 0

/-- Public key number from ρ and t. -/
def pkF (p : Params) (rho : Nat) (t : List (List Nat)) : Nat :=
  Nat.add rho (Nat.mul (Nat.pow 256 32)
    (catF (Nat.pow 256 320) (fun i => packF (Nat.pow 2 10) (mapF p2hi (getF [] i t))) p.k 0))

/-- Packed s₁ or s₂. -/
def etaPackF (p : Params) (s : List (List Nat)) (n : Nat) : Nat :=
  catF (Nat.pow 256 (Nat.mul 32 p.etaBits)) (fun i => packF (Nat.pow 2 p.etaBits) (mapF (cenSub p.eta) (getF [] i s))) n 0

/-- Secret key number. -/
def skF (p : Params) (rho key tr : Nat) (s1 s2 t : List (List Nat)) : Nat :=
  Nat.add rho (Nat.mul (Nat.pow 256 32) (Nat.add key (Nat.mul (Nat.pow 256 32) (Nat.add tr (Nat.mul (Nat.pow 256 64)
    (Nat.add (etaPackF p s1 p.l) (Nat.mul (Nat.pow 256 (Nat.mul p.l (Nat.mul 32 p.etaBits)))
      (Nat.add (etaPackF p s2 p.k) (Nat.mul (Nat.pow 256 (Nat.mul p.k (Nat.mul 32 p.etaBits)))
        (catF (Nat.pow 256 416) (fun i => packF (Nat.pow 2 13) (mapF (fun c => cenSub 4096 (p2lo c)) (getF [] i t))) p.k 0))))))))))

/-- The vector t = A s₁ + s₂. -/
def tF (p : Params) (aHat : List (List (List Nat))) (s1 s2 : List (List Nat)) : List (List Nat) :=
  (fun w => tabF (fun i => addF (getF [] i w) (getF [] i s2)) p.k 0) (matF p aHat (mapF nttF s1))

/-- Key generation: (PK, SK) as little-endian numbers. -/
def keyGenF (p : Params) (xi : Nat) : Option (Nat × Nat) :=
  force (shF (Nat.add xi (Nat.mul (Nat.pow 256 32) (Nat.add p.k (Nat.mul p.l 256)))) 34 128) fun seeds =>
  force (Nat.mod seeds (Nat.pow 256 32)) fun rho =>
  force (Nat.mod (Nat.div seeds (Nat.pow 256 32)) (Nat.pow 256 64)) fun rho' =>
  Option.rec none (fun aHat =>
    Option.rec none (fun s1 =>
      Option.rec none (fun s2 =>
        (fun t =>
          force (pkF p rho t) fun PK =>
          some (PK, skF p rho (Nat.div seeds (Nat.pow 256 96)) (shF PK p.pkBytes 64) s1 s2 t))
        (tF p aHat s1 s2))
      (optTabF (fun r => rejBoundedF p.eta rho' (Nat.add r p.l)) p.k 0 []))
    (optTabF (fun r => rejBoundedF p.eta rho' r) p.l 0 []))
  (expandAF p.k p.l rho)

/-! ### Signing: does the first attempt succeed? -/

/-- Decoded residues of an offset-encoded polynomial. -/
def resF (w g V : Nat) : List Nat :=
  unpF (Nat.pow 2 w) (fun d => Nat.mod (Nat.sub (Nat.add 8380417 g) d) 8380417) 256 V

/-- The rejection checks. -/
def finishF (p : Params) (z wcs2 ct0 : List (List Nat)) : Bool :=
  bc (allF (allF (nmOk (Nat.sub p.gamma1 p.beta))) z)
    (bc (allF (allF (lbOk p.gamma2 (Nat.sub p.gamma2 p.beta))) wcs2)
      (bc (allF (allF (nmOk p.gamma2)) ct0)
        (Nat.ble (sumF (fun i => hcF p.gamma2 256 (mapF negF (getF [] i ct0)) (addF (getF [] i wcs2) (getF [] i ct0)))
          p.k 0 0) p.omega) false) false) false

/-- Commitment hash number of a high-bits vector. -/
def cHashF (p : Params) (mu : Nat) (w1 : List (List Nat)) : Nat :=
  shF (Nat.add mu (Nat.mul (Nat.pow 256 64)
    (catF (Nat.pow 256 (Nat.mul 32 p.w1Bits)) (fun i => w1F p.w1Bits (getF [] i w1)) p.k 0)))
    (Nat.add 64 (Nat.mul p.k (Nat.mul 32 p.w1Bits))) p.lambdaBytes

/-- NTT⁻¹(ĉ ∘ v̂ᵢ) for every component. -/
def scF (ch : List Nat) (v : List (List Nat)) : List (List Nat) := mapF (fun x => inttF (mulF ch x)) v

/-- Response part of one signing attempt. -/
def respondF (p : Params) (s1h s2h t0h y w : List (List Nat)) (ct : Nat) : Bool :=
  Option.rec false (fun c =>
    (fun ch =>
      (fun cs1 cs2 =>
        finishF p
          (tabF (fun j => addF (getF [] j y) (getF [] j cs1)) p.l 0)
          (tabF (fun i => subF (getF [] i w) (getF [] i cs2)) p.k 0)
          (scF ch t0h)) (scF ch s1h) (scF ch s2h))
      (nttF c))
    (sampleBallF ct p.lambdaBytes p.tau)

def maskF (p : Params) (rho'' : Nat) : List (List Nat) :=
  tabF (fun r => resF p.zBits p.gamma1
    (shF (Nat.add rho'' (Nat.mul (Nat.pow 256 64) r)) 66 (Nat.mul 32 p.zBits))) p.l 0

/-- Decoded s₁, s₂ or t₀: n polynomials of w bits from byte offset off. -/
def decF (w g SK off n : Nat) : List (List Nat) :=
  tabF (fun i => resF w g (Nat.div SK (Nat.pow 256 (Nat.add off (Nat.mul (Nat.mul 32 w) i))))) n 0

/-- Success of the first signing attempt on the secret key number SK. -/
def signOkF (p : Params) (SK msg mlen rnd : Nat) : Bool :=
  force (Nat.mod SK (Nat.pow 256 32)) fun rho =>
  Option.rec false (fun aHat =>
    force (shF (Nat.add (Nat.mod (Nat.div SK (Nat.pow 256 64)) (Nat.pow 256 64)) (Nat.mul (Nat.pow 256 64) msg))
      (Nat.add 64 mlen) 64) fun mu =>
    force (shF (Nat.add (Nat.mod (Nat.div SK (Nat.pow 256 32)) (Nat.pow 256 32))
      (Nat.mul (Nat.pow 256 32) (Nat.add rnd (Nat.mul (Nat.pow 256 32) mu)))) 128 64) fun rho'' =>
    (fun y =>
      (fun w =>
        force (cHashF p mu (mapF (mapF (hbF p.gamma2)) w)) fun ct =>
        respondF p
          (mapF nttF (decF p.etaBits p.eta SK 128 p.l))
          (mapF nttF (decF p.etaBits p.eta SK (Nat.add 128 (Nat.mul (Nat.mul 32 p.etaBits) p.l)) p.k))
          (mapF nttF (decF 13 4096 SK (Nat.add 128 (Nat.mul (Nat.mul 32 p.etaBits) (Nat.add p.l p.k))) p.k))
          y w ct)
        (matF p aHat (mapF nttF y)))
      (maskF p rho''))
  (expandAF p.k p.l rho)

/-- Key generation from ξ = 0 and one deterministic signing attempt on a one-byte message with
    the empty context. The leading two zero bytes encode the domain and context length. -/
def checkF (p : Params) (msg : Nat) : Bool :=
  Option.rec false (fun ks => Prod.rec (fun _ SK => force SK fun SK => signOkF p SK (Nat.mul 65536 msg) 3 0) ks) (keyGenF p 0)

end

end Spec.MlDsa.WitnessFast
