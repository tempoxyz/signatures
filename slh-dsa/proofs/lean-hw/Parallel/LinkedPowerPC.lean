import Init.Data.BitVec.Lemmas
import Init.Omega

namespace Parallel.LinkedPowerPC

abbrev Address := BitVec 64

/-- REL24 selects the text entry after applying a common load bias. -/
theorem rel24 (base place entry : Address) :
    base + place + (entry - place) = base + entry := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    _ = (base + entry) + (place + -place) := by ac_rfl
    _ = _ := by simp [BitVec.add_right_neg]

/-- The scaled REL24 immediate reconstructs the byte displacement of an aligned entry. -/
theorem rel24_scaled (base place entry : Int) (aligned : (entry - place) % 4 = 0) :
    base + place + 4 * ((entry - place) / 4) = base + entry := by
  omega

/-- Patching the REL24 displacement preserves relative addressing and the
link flag of the source opcode. -/
theorem rel24_word_fields (field : BitVec 32) :
    let mask : BitVec 32 := 0x03fffffc
    let branch : BitVec 32 := 0x48000001 ||| (field &&& mask)
    branch &&& ~~~mask = 0x48000001 ∧ branch &&& mask = field &&& mask := by
  let op : BitVec 32 := 0x48000001
  let mask : BitVec 32 := 0x03fffffc
  have outside : op &&& ~~~mask = op := by decide
  have inside : op &&& mask = 0 := by decide
  change (op ||| (field &&& mask)) &&& ~~~mask = op ∧
    (op ||| (field &&& mask)) &&& mask = field &&& mask
  simp [BitVec.and_or_distrib_right, BitVec.and_assoc, outside, inside]

/-- Sign-extending the encoded byte displacement recovers the original
in-range REL24 displacement. -/
theorem rel24_signed_field (displacement : Int)
    (lower : -33554432 ≤ displacement) (upper : displacement < 33554432) :
    let encoded := displacement % 67108864
    (if encoded < 33554432 then encoded else encoded-67108864) = displacement := by
  dsimp
  split <;> omega

/-- A signed low half and a carry-adjusted high half reconstruct a TOC displacement. -/
theorem toc_halves (displacement : Int) :
    ((displacement + 32768) / 65536) * 65536 +
      ((displacement + 32768) % 65536 - 32768) = displacement := by
  omega

/-- The descriptor's TOC plus the linked displacement selects the same data after loading. -/
theorem toc_slide (base toc target : Address) :
    base + toc + (target - toc) = base + target :=
  rel24 base toc target

end Parallel.LinkedPowerPC
