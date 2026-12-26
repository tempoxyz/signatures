/-
`wots_digits::<24>` against FIPS 205: the 48 nibbles of the message and the three checksum digits
are `Spec.wotsDigits` for `n = 16`, `lg w = 4`.
-/
import Harness.Shake.WDigBase
open Harness.Shake.WDig

namespace Harness.Shake.WDig24

/-- The checksum word the binary computes: `16·(720 − Σ digits)`. -/
def csumX (ds : List Nat) : Nat := 16 * (720 - ds.sum)

/-- The 51 digits `wots_digits::<24>` returns. -/
def wdig (msg : List (BitVec 8)) : List Nat :=
  digs msg ++ [(csumX (digs msg) >>> 12) % 16, (csumX (digs msg) >>> 8) % 16,
    (csumX (digs msg) >>> 4) % 16]

theorem base2b_digs (msg : List (BitVec 8)) (hl : msg.length = 24) :
    Spec.base2b msg 4 48 = digs msg := by
  rw [Spec.base2b, show (48 : Nat) = 2 * 24 from rfl, go_digs msg 24 0 0 (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

/-- `wots_digits::<24>` computes FIPS 205's base-`w` digits with checksum (Algorithm 7, lines 1–7). -/
theorem wotsDigits_eq (p : Spec.Params) (hn : p.n = 24) (hl : p.lgw = 4) (msg : List (BitVec 8))
    (hm : msg.length = 24) : Spec.wotsDigits p msg = wdig msg := by
  have h1 : p.len1 = 48 := by simp only [Spec.Params.len1, hn, hl]
  have h2 : p.len2 = 3 := by
    simp only [Spec.Params.len2, Spec.Params.len1, Spec.Params.w, hn, hl]; decide
  have hw : p.w = 16 := by simp only [Spec.Params.w, hl]
  simp only [Spec.wotsDigits, h1, h2, hw, hl, base2b_digs msg hm]
  rw [foldl_csum _ (digs_le msg) 0]
  have hlen : (digs msg).length = 48 := by rw [digs_length, hm]
  have hs := sum_le _ (digs_le msg)
  rw [hlen] at hs
  have hX : (0 + (15 * 48 - (digs msg).sum)) <<< ((8 - 3 * 4 % 8) % 8) = csumX (digs msg) := by
    rw [Nat.shiftLeft_eq]; simp only [csumX, Nat.reduceMul, Nat.reduceMod, Nat.reduceSub, Nat.reducePow]; omega
  rw [hlen]
  rw [show (3 * 4 + 7) / 8 = 2 from rfl, hX, csum_digits _ (by simp only [csumX]; omega)]
  rfl

end Harness.Shake.WDig24
