import Init.Data.BitVec.Lemmas
import Init.Omega

namespace Parallel.LinkedElf64

abbrev Address := BitVec 64

/-- A RIP-relative displacement survives a common ELF load bias. -/
theorem rip_relative (base place target : Address) (next : Address) :
    base + place + next + (target - next - place) = base + target := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    _ = (base + target) + (place + -place) + (next + -next) := by ac_rfl
    _ = _ := by simp [BitVec.add_right_neg]

/-- AArch64 branches use the instruction address itself as the PC. -/
theorem arm_relative (base place target : Address) :
    base + place + (target - place) = base + target := by
  simpa using rip_relative base place target 0

/-- ADRP and its low twelve bits reconstruct the target under a page-aligned bias. -/
theorem arm_page (base place target : Int) (aligned : base % 4096 = 0) :
    ((base + place) / 4096) * 4096 + (target / 4096 - place / 4096) * 4096
      + target % 4096 = base + target := by
  omega

/-- A checked scaled load consumes the same low bits as an unscaled address add. -/
theorem arm_scaled_low (target scale : Int) (aligned : (target % 4096) % scale = 0) :
    (target % 4096) / scale * scale = target % 4096 := by
  have h := Int.ediv_mul_add_emod (target % 4096) scale
  rw [aligned, Int.add_zero] at h
  exact h

end Parallel.LinkedElf64
