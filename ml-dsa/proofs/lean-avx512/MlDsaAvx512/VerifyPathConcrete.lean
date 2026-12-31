module
public import MlDsaAvx512.VerifyPath

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.Result
open Aeneas.Std.CoreArch Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.core.core_arch.x86
open ml_dsa_extract_avx512

namespace MlDsaAvx512

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.internalConstructors false

/-- FIPS 204, Algorithm 36: nearest multiple, ties toward the lower one.
When the multiple is q-1, replace it by q (high part zero). -/
def fipsDecompose (x gamma : Nat) : Nat × Int :=
  let alpha := 2 * gamma
  let k := (x + gamma - 1) / alpha
  (if k = (QNat - 1) / alpha then 0 else k,
   if k = (QNat - 1) / alpha then (x : Int) - QNat else (x : Int) - (alpha * k : Nat))

/-- FIPS 204 Algorithm 40, on a canonical coefficient. -/
def fipsUseHint (x : Nat) (h : Bool) (gamma : Nat) : Nat :=
  let d := fipsDecompose x gamma
  let m := (QNat - 1) / (2 * gamma)
  if h then
    if 0 < d.2 then (d.1 + 1) % m else (d.1 + m - 1) % m
  else d.1

def verifyGamma2 (is44 : Bool) : Nat := (QNat - 1) / (if is44 then 88 else 32)

private theorem fipsHigh (x g : Nat) :
    (fipsDecompose x g).1 =
      (if (x + g - 1) / (2*g) = (QNat - 1) / (2*g) then 0 else (x + g - 1) / (2*g)) := rfl

private theorem mask15 (v : BitVec 32) : (v &&& 15#32).toNat = v.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

private theorem rounded44 (x : Nat) (hx : x < 8380417) :
    (((x + 127) % 4294967296 / 128 * 11275 % 4294967296 + 8388608) %
        4294967296) / 16777216 = (x + 95232 - 1) / 190464 := by
  let e := (x + 127) / 128
  have he : e ≤ 65472 := by unfold e; omega
  have heq : (x + 127) % 4294967296 / 128 = e := by
    rw [Nat.mod_eq_of_lt (show x + 127 < 4294967296 by omega)]
  rw [heq, Nat.mod_eq_of_lt (show e * 11275 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show e * 11275 + 8388608 < 4294967296 by omega)]
  let k := (x + 95232 - 1) / 190464
  have hlo : 1488 * k ≤ e + 743 := by unfold k e; omega
  have hhi : e ≤ 1488 * k + 744 := by unfold k e; omega
  have hk : k ≤ 44 := by unfold k; omega
  omega

private theorem wrap44 (t : BitVec 32) (k : Nat) (hk : k ≤ 44) (ht : t.toNat = k) :
    (if BitVec.ult 43#32 t then 0#32 else t).toNat = (if k = 44 then 0 else k) := by
  simp only [BitVec.ult, decide_eq_true_eq, ht]
  split <;> split <;> simp only [BitVec.toNat_ofNat] at * <;> omega

private theorem reciprocalNat (x m b : BitVec 32) (n : Nat) :
    (((((x + 127#32) >>> 7) * m + b) >>> n)).toNat =
    (((x.toNat + 127) % 4294967296 / 128 * m.toNat % 4294967296 + b.toNat) %
        4294967296) / 2^n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  rfl

private theorem reciprocal44 (x : BitVec 32) (hx : x.toNat < 8380417) :
    (((((x + 127#32) >>> 7) * 11275#32 + (1#32 <<< 23)) >>> 24)).toNat = (x.toNat + 95232 - 1) / 190464 := by
  rw [reciprocalNat, show (1#32 <<< 23).toNat = 8388608 from rfl,
    show (11275#32).toNat = 11275 from rfl, show (2:Nat)^24 = 16777216 from rfl]
  exact rounded44 x.toNat hx

private theorem high44 (x : BitVec 32) (hx : x.toNat < 8380417) :
    let t := (((x + 127#32) >>> 7) * 11275#32 + (1#32 <<< 23)) >>> 24
    (if BitVec.ult 43#32 t then 0#32 else t).toNat = (fipsDecompose x.toNat 95232).1 := by
  have hk : (x.toNat + 95232 - 1) / 190464 ≤ 44 := by omega
  have ht := reciprocal44 x hx
  rw [fipsHigh, show 2 * 95232 = (190464 : Nat) from rfl,
      show (QNat - 1) / 190464 = 44 from rfl]
  dsimp only
  exact wrap44 _ _ hk ht

private theorem rounded16 (x : Nat) (hx : x < 8380417) :
    (((x + 127) % 4294967296 / 128 * 1025 % 4294967296 + 2097152) %
        4294967296) / 4194304 = (x + 261888 - 1) / 523776 := by
  let e := (x + 127) / 128
  have he : e ≤ 65472 := by unfold e; omega
  have heq : (x + 127) % 4294967296 / 128 = e := by
    rw [Nat.mod_eq_of_lt (show x + 127 < 4294967296 by omega)]
  rw [heq, Nat.mod_eq_of_lt (show e * 1025 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show e * 1025 + 2097152 < 4294967296 by omega)]
  let k := (x + 261888 - 1) / 523776
  have hlo : 4092 * k ≤ e + 2045 := by unfold k e; omega
  have hhi : e ≤ 4092 * k + 2046 := by unfold k e; omega
  have hk : k ≤ 16 := by unfold k; omega
  omega

private theorem reciprocal16 (x : BitVec 32) (hx : x.toNat < 8380417) :
    (((((x + 127#32) >>> 7) * 1025#32 + (1#32 <<< 21)) >>> 22)).toNat = (x.toNat + 261888 - 1) / 523776 := by
  rw [reciprocalNat, show (1#32 <<< 21).toNat = 2097152 from rfl,
    show (1025#32).toNat = 1025 from rfl, show (2:Nat)^22 = 4194304 from rfl]
  exact rounded16 x.toNat hx

private theorem high16 (x : BitVec 32) (hx : x.toNat < 8380417) :
    (((((x + 127#32) >>> 7) * 1025#32 + (1#32 <<< 21)) >>> 22) &&& 15#32).toNat =
      (fipsDecompose x.toNat 261888).1 := by
  have hk : (x.toNat + 261888 - 1) / 523776 ≤ 16 := by omega
  have ht := reciprocal16 x hx
  rw [mask15, ht, fipsHigh, show 2 * 261888 = (523776 : Nat) from rfl,
      show (QNat - 1) / 523776 = 16 from rfl]
  clear ht
  split <;> omega

private theorem unsignedSubOne (u g : BitVec 32) (hg : g.toNat < 8380417) :
    BitVec.ult (u - 1#32) g = true ↔ 1 ≤ u.toNat ∧ u.toNat ≤ g.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub]
  change (4294967295 + u.toNat) % 4294967296 < g.toNat ↔ _
  have hu : u.toNat < 4294967296 := u.isLt
  omega

private theorem lowSign (x y g : BitVec 32) (hx : x.toNat < 8380417)
    (hy : y.toNat < 8380417) (hg : g.toNat < 8380417) :
    let z := x - y
    let r := if BitVec.slt z 0#32 then z + 8380417#32 else z
    (BitVec.ult (r - 1#32) g = true ↔
      let u := if x.toNat < y.toNat then 8380417 + x.toNat - y.toNat else x.toNat - y.toNat
      1 ≤ u ∧ u ≤ g.toNat) := by
  have hz : (x - y).toInt = (x.toNat : Int) - y.toNat := by
    rw [BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt (x := x) (by omega),
      BitVec.toInt_eq_toNat_of_lt (x := y) (by omega)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hneg : BitVec.slt (x - y) 0#32 = true ↔ x.toNat < y.toNat := by
    simp only [BitVec.slt, decide_eq_true_eq, hz, show (0#32).toInt = 0 from rfl]
    omega
  simp only [unsignedSubOne _ g hg, hneg]
  split
  · have hadd : (x - y + 8380417#32).toInt = (x.toNat : Int) - y.toNat + 8380417 := by
      rw [BitVec.toInt_add, hz, show (8380417#32).toInt = 8380417 from rfl]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [BitVec.toInt_eq_toNat_cond] at hadd
    have hb := (x - y + 8380417#32).isLt
    split at hadd <;> omega
  · rw [BitVec.toNat_sub_of_le (by change y.toNat ≤ x.toNat; omega)]

private theorem decompFacts (x g : Nat) (hx : x < 8380417) (hg : g = 95232 ∨ g = 261888) :
    let d := fipsDecompose x g
    let y := d.1 * (2 * g)
    let u := if x < y then 8380417 + x - y else x - y
    d.1 < (QNat - 1) / (2 * g) ∧ y < 8380417 ∧
      ((1 ≤ u ∧ u ≤ g) ↔ 0 < d.2) := by
  rcases hg with rfl | rfl
  · let k := (x + 95232 - 1) / 190464
    let r := if k = 44 then 0 else k
    let y := r * 190464
    let u := if x < y then 8380417 + x - y else x - y
    change r < 44 ∧ y < 8380417 ∧ ((1 ≤ u ∧ u ≤ 95232) ↔
      0 < (if k = 44 then (x : Int) - 8380417 else (x : Int) - (190464 * k : Nat)))
    unfold u y r k
    split <;> split <;> omega
  · let k := (x + 261888 - 1) / 523776
    let r := if k = 16 then 0 else k
    let y := r * 523776
    let u := if x < y then 8380417 + x - y else x - y
    change r < 16 ∧ y < 8380417 ∧ ((1 ≤ u ∧ u ≤ 261888) ↔
      0 < (if k = 16 then (x : Int) - 8380417 else (x : Int) - (523776 * k : Nat)))
    unfold u y r k
    split <;> split <;> omega

private theorem hintMove (x r : BitVec 32) (g : Nat)
    (hx : x.toNat < 8380417) (hg : g = 95232 ∨ g = 261888)
    (hr : r.toNat = (fipsDecompose x.toNat g).1) :
    let z := x - r * BitVec.ofNat 32 (2*g)
    let u := if BitVec.slt z 0#32 then z + 8380417#32 else z
    BitVec.ult (u - 1#32) (BitVec.ofNat 32 g) = true ↔ 0 < (fipsDecompose x.toNat g).2 := by
  obtain ⟨_, hy, hs⟩ := decompFacts x.toNat g hx hg
  have he : (r * BitVec.ofNat 32 (2*g)).toNat = (fipsDecompose x.toNat g).1 * (2*g) := by
    rw [BitVec.toNat_mul, hr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 2*g < 2^32 by omega), Nat.mod_eq_of_lt (by omega)]
  have eg : (BitVec.ofNat 32 g).toNat = g := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  have h := lowSign x (r * BitVec.ofNat 32 (2*g)) (BitVec.ofNat 32 g) hx (by rw [he]; exact hy) (by rw [eg]; omega)
  dsimp only at h
  rw [h, he, eg]
  exact hs

private theorem adjust44 (r : BitVec 32) (hb : r.toNat < 44) (up : Bool) :
    (if up then (if r + 1#32 == 44#32 then 0#32 else r + 1#32)
      else (if r == 0#32 then 43#32 else r - 1#32)).toNat =
    (if up then (r.toNat + 1) % 44 else (r.toNat + 44 - 1) % 44) := by
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_add] <;> split <;> simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at * <;> omega

private theorem adjust16 (r : BitVec 32) (hb : r.toNat < 16) (up : Bool) :
    ((r + (if up then 1#32 else BitVec.ofInt 32 (-1))) &&& 15#32).toNat =
    (if up then (r.toNat + 1) % 16 else (r.toNat + 16 - 1) % 16) := by
  rw [mask15, BitVec.toNat_add]
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte,
    show (BitVec.ofInt 32 (-1)).toNat = 4294967295 from rfl,
    show (1#32).toNat = 1 from rfl] <;> omega


private theorem finishHint (x g r m : Nat) (up : Bool)
    (hr : r = (fipsDecompose x g).1)
    (hm : (QNat - 1) / (2*g) = m)
    (hs : up = true ↔ 0 < (fipsDecompose x g).2) :
    (if up then (r + 1) % m else (r + m - 1) % m) = fipsUseHint x true g := by
  simp only [fipsUseHint, ↓reduceIte, hr, hm, hs]

private theorem move44 (x r : BitVec 32) (hx : x.toNat < 8380417)
    (hr : r.toNat = (fipsDecompose x.toNat 95232).1) :
    let z := x - r * 190464#32
    let u := if BitVec.slt z 0#32 then z + 8380417#32 else z
    (if BitVec.ult (u - 1#32) 95232#32 then
       (if r + 1#32 == 44#32 then 0#32 else r + 1#32)
     else (if r == 0#32 then 43#32 else r - 1#32)).toNat =
      fipsUseHint x.toNat true 95232 := by
  have hm := hintMove x r 95232 hx (.inl rfl) hr
  have hb : r.toNat < 44 := hr.symm ▸ (decompFacts x.toNat 95232 hx (.inl rfl)).1
  dsimp only at hm
  rw [show BitVec.ofNat 32 (2 * 95232) = 190464#32 from rfl] at hm
  dsimp only
  rw [adjust44 r hb]
  exact finishHint _ 95232 _ 44 _ hr rfl hm

private theorem move16 (x r : BitVec 32) (hx : x.toNat < 8380417)
    (hr : r.toNat = (fipsDecompose x.toNat 261888).1) :
    let z := x - r * 523776#32
    let u := if BitVec.slt z 0#32 then z + 8380417#32 else z
    ((r + (if BitVec.ult (u - 1#32) 261888#32 then 1#32 else BitVec.ofInt 32 (-1))) &&&
      15#32).toNat = fipsUseHint x.toNat true 261888 := by
  have hm := hintMove x r 261888 hx (.inr rfl) hr
  have hb : r.toNat < 16 := hr.symm ▸ (decompFacts x.toNat 261888 hx (.inr rfl)).1
  dsimp only at hm
  rw [show BitVec.ofNat 32 (2 * 261888) = 523776#32 from rfl] at hm
  dsimp only
  rw [adjust16 r hb]
  exact finishHint _ 261888 _ 16 _ hr rfl hm

private def hintHigh (x_lane : BitVec 32) (is_44 : Bool) : BitVec 32 :=
  let a1 := (x_lane + 127#32) >>> 7
  if is_44 then
    let t := (a1 * 11275#32 + (1#32 <<< 23)) >>> 24
    if BitVec.ult 43#32 t then 0#32 else t
  else
    (a1 * 1025#32 + (1#32 <<< 21)) >>> 22 &&& 15#32

private def hintAdjust (x_lane r1 q : BitVec 32) (hint_bit is_44 : Bool) : BitVec 32 :=
  if !hint_bit then r1
  else
    let two_gamma2 : BitVec 32 := if is_44 then 190464#32 else 523776#32
    let gamma2 : BitVec 32 := if is_44 then 95232#32 else 261888#32
    let r0_raw := x_lane - r1 * two_gamma2
    let r0 := if BitVec.slt r0_raw 0#32 then r0_raw + q else r0_raw
    if is_44 then
      let r1_up_raw := r1 + 1#32
      let r1_up := if r1_up_raw == 44#32 then 0#32 else r1_up_raw
      let r1_dn := if r1 == 0#32 then 43#32 else r1 - 1#32
      if BitVec.ult (r0 - 1#32) gamma2 then r1_up else r1_dn
    else
      let delta : BitVec 32 := if BitVec.ult (r0 - 1#32) gamma2 then 1#32 else (BitVec.ofInt 32 (-1))
      (r1 + delta) &&& 15#32

private theorem hintHigh_spec (x : BitVec 32) (mode : Bool) (hx : x.toNat < QNat) :
    (hintHigh x mode).toNat = (fipsDecompose x.toNat (verifyGamma2 mode)).1 := by
  cases mode <;> simp only [hintHigh, Bool.false_eq_true, ↓reduceIte,
    show verifyGamma2 true = 95232 from rfl, show verifyGamma2 false = 261888 from rfl]
  · exact high16 x hx
  · exact high44 x hx

private theorem hintAdjust_spec (x r : BitVec 32) (h mode : Bool) (hx : x.toNat < QNat)
    (hr : r.toNat = (fipsDecompose x.toNat (verifyGamma2 mode)).1) :
    (hintAdjust x r 8380417#32 h mode).toNat = fipsUseHint x.toNat h (verifyGamma2 mode) := by
  cases h
  · exact hr
  · cases mode
    · exact move16 x r hx hr
    · exact move44 x r hx hr

/-- Both SIMD reciprocal-multiply decompositions, sign tests and wrap cases
implement FIPS 204 UseHint, including zero low bits and the q-1 boundary. -/
theorem scalarUseHintLane_eq_fips204 (x : BitVec 32) (h mode : Bool) (hx : x.toNat < QNat) :
    (scalarUseHintLane x h mode).toNat = fipsUseHint x.toNat h (verifyGamma2 mode) := by
  change (hintAdjust x (hintHigh x mode) Q32 h mode).toNat = _
  rw [show Q32 = 8380417#32 by rfl]
  exact hintAdjust_spec x (hintHigh x mode) h mode hx (hintHigh_spec x mode hx)

/-- SimpleBitPack (Algorithm 16) as a little-endian radix expansion. -/
def packDigits (radix : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + radix * packDigits radix cs

def lowBytes (n word : Nat) : List (BitVec 8) :=
  (List.range n).map fun j => BitVec.ofNat 8 (word / 256 ^ j)

/-- Algorithm 28, one polynomial. Four six-bit coefficients or two four-bit
coefficients end at an exact byte boundary, so groups concatenate unchanged. -/
def fipsW1Encode (mode : Bool) (w : Nat → Nat) : List (BitVec 8) :=
  if mode then
    (List.range 64).flatMap fun j => lowBytes 3 (packDigits 64
      [w (4*j), w (4*j+1), w (4*j+2), w (4*j+3)])
  else
    (List.range 128).flatMap fun j => lowBytes 1 (packDigits 16 [w (2*j), w (2*j+1)])

/-- Byte-level model of use_hint_encode_w1_16: narrowing, saturating
maddubs with byte weights [1,64] or [1,16], then madd with [1,4096]
and the three-byte shuffle (44) or unsigned byte saturation (65/87). -/
def encodeW1 (mode : Bool) (w : Nat → Nat) : List (BitVec 8) :=
  let pair := fun r i => min 32767 (w i % 256 + r * (w (i+1) % 256))
  if mode then
    (List.range 64).flatMap fun j =>
      lowBytes 3 (pair 64 (4*j) + 4096 * pair 64 (4*j+2))
  else
    (List.range 128).flatMap fun j => [BitVec.ofNat 8 (min 255 (pair 16 (2*j)))]

theorem encode_w1_eq_fips204 (mode : Bool) (w : Nat → Nat)
    (hw : ∀ i < 256, w i < if mode then 44 else 16) :
    encodeW1 mode w = fipsW1Encode mode w := by
  cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte, encodeW1, fipsW1Encode] at *
  · rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have h0 := hw (2*j) (by omega)
    have h1 := hw (2*j+1) (by omega)
    rw [Nat.mod_eq_of_lt (show w (2*j) < 256 by omega),
        Nat.mod_eq_of_lt (show w (2*j+1) < 256 by omega),
        Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    simp [packDigits, lowBytes, List.range_succ]
  · rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have h0 := hw (4*j) (by omega)
    have h1 := hw (4*j+1) (by omega)
    have h2 := hw (4*j+2) (by omega)
    have h3 := hw (4*j+3) (by omega)
    simp only [packDigits, show 4*j+2+1 = 4*j+3 by omega]
    rw [Nat.mod_eq_of_lt (show w (4*j) < 256 by omega),
        Nat.mod_eq_of_lt (show w (4*j+1) < 256 by omega),
        Nat.mod_eq_of_lt (show w (4*j+2) < 256 by omega),
        Nat.mod_eq_of_lt (show w (4*j+3) < 256 by omega),
        Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    congr 1
    omega

/-- Live extracted UseHint on sixteen canonical inputs. -/
theorem avx512_use_hint_16_fips204
    (x : __m512i) (mask : U16) (mode : Bool)
    (hx : ∀ i < 16, (getLane x.bits 32 i).toNat < QNat)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.use_hint_16 x mask mode ⦃ out =>
      ∀ i < 16, (getLane out.bits 32 i).toNat =
        fipsUseHint (getLane x.bits 32 i).toNat (mask.bv.getLsbD i) (verifyGamma2 mode) ⦄ := by
  apply WP.spec_mono (avx512_use_hint_16_spec x mask mode hfeat)
  intro out hout i hi
  rw [hout i hi]
  exact scalarUseHintLane_eq_fips204 _ _ _ (hx i hi)

/-- Concrete inverse transform feeding the fused hint step. -/
def verifyInv (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvNtt256 mlDsaNegZetaStd mlDsaNegZetaBar
    mlDsaScalingLast mlDsaScalingLastBar mlDsaScalingScale mlDsaScalingScaleBar f

theorem verifyInv_range (f : Nat → BitVec 32)
    (hf : ∀ i < 256, -QInt < (f i).toInt ∧ (f i).toInt < QInt) (i : Nat) (hi : i < 256) :
    0 ≤ (verifyInv f i).toInt ∧ (verifyInv f i).toInt < QInt ∧
    (verifyInv f i).toNat < QNat ∧
    (verifyInv f i).toNat = (mathInvNtt256 (fun j => (f j).toInt) i).toNat := by
  obtain ⟨h0, h1, h2, h3⟩ := scalarInvNtt256_concrete_bounds_and_mod f hf i hi
  refine ⟨h0, h1, h2, ?_⟩
  rw [← h3, BitVec.toInt_eq_toNat_of_lt (by unfold QNat at h2; omega)]
  exact (Int.toNat_natCast _).symm

theorem avx512_fused_verify_row_concrete
    (a b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize)
    (masks : Aeneas.Std.Array U16 16#usize) (mode : Bool)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.fused_verify_row (Slice.len a) (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d) masks mode mlDsaZLong mlDsaZbLong
      mlDsaInvZ4 mlDsaInvZ4q mlDsaInvZ5 mlDsaInvZ5q mlDsaInvZ6 mlDsaInvZ6q mlDsaInvZ7 mlDsaInvZ7q
      mlDsaLastI32 mlDsaLastBarI32 mlDsaScaleI32 mlDsaScaleBarI32 ⦃ out =>
        ∀ i < 256, polyOfRegs out i =
          scalarUseHintPoly masks mode (verifyInv (scalarDotMinusPoly a b c d)) i ⦄ := by
  exact avx512_fused_verify_row_spec a b c d masks mode hab mlDsaZLong mlDsaZbLong
    mlDsaInvZ4 mlDsaInvZ4q mlDsaInvZ5 mlDsaInvZ5q mlDsaInvZ6 mlDsaInvZ6q mlDsaInvZ7 mlDsaInvZ7q
    mlDsaLastI32 mlDsaLastBarI32 mlDsaScaleI32 mlDsaScaleBarI32
    mlDsaNegZetaStd mlDsaNegZetaBar mlDsaZLong_inv_spec mlDsaZbLong_inv_spec
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    (fun k hk l hl => mkShortTable8_getLane _ k hk l hl)
    hfeat

/-- With a signed dot-product bound, the fused row returns exactly Algorithm 40
on the mathematical inverse transform, with no canonicality assumption on its output. -/
theorem avx512_fused_verify_row_fips204
    (a b : Slice (Aeneas.Std.Array __m512i 16#usize))
    (c d : Aeneas.Std.Array __m512i 16#usize)
    (masks : Aeneas.Std.Array U16 16#usize) (mode : Bool)
    (hab : (Slice.len a : Nat) ≤ Slice.len b)
    (hdot : ∀ i < 256, -QInt < (scalarDotMinusPoly a b c d i).toInt ∧
      (scalarDotMinusPoly a b c d i).toInt < QInt)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.fused_verify_row (Slice.len a) (unpackRows a) (unpackRows b) (unpackRow c) (unpackRow d) masks mode mlDsaZLong mlDsaZbLong
      mlDsaInvZ4 mlDsaInvZ4q mlDsaInvZ5 mlDsaInvZ5q mlDsaInvZ6 mlDsaInvZ6q mlDsaInvZ7 mlDsaInvZ7q
      mlDsaLastI32 mlDsaLastBarI32 mlDsaScaleI32 mlDsaScaleBarI32 ⦃ out =>
        ∀ i (hi : i < 256), (polyOfRegs out i).toNat = fipsUseHint
          (mathInvNtt256 (fun j => (scalarDotMinusPoly a b c d j).toInt) i).toNat
          ((masks.val[i / 16]'(by rw [masks.property]; scalar_tac)).bv.getLsbD (i % 16))
          (verifyGamma2 mode) ⦄ := by
  apply WP.spec_mono (avx512_fused_verify_row_concrete a b c d masks mode hab hfeat)
  intro out hout i hi
  obtain ⟨_, _, hlt, he⟩ := verifyInv_range _ hdot i hi
  rw [hout i hi, scalarUseHintPoly, dif_pos hi, scalarUseHintLane_eq_fips204 _ _ _ hlt, he]

end MlDsaAvx512
