import Init.Data.BitVec.Lemmas

namespace Parallel.LinkedI686

abbrev Address := BitVec 32

/-- A relocated near relative call still selects its symbol at any load base. -/
theorem relative_call (base place symbol : Address) :
    base + place + 4 + (symbol - 4 - place) = base + symbol := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    _ = (base + symbol) + (place + -place) + ((4 : Address) + -(4 : Address)) := by ac_rfl
    _ = _ := by simp [BitVec.add_right_neg]

/-- The local call-and-pop thunk adds the relocation to its return address. -/
theorem pic_thunk (base returnAddress place got : Address) :
    base + returnAddress + (got + (place - returnAddress) - place) = base + got := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    _ = (base + got) + (returnAddress + -returnAddress) + (place + -place) := by ac_rfl
    _ = _ := by simp [BitVec.add_right_neg]

/-- Both the symbol address and an optional addend survive GOT-relative addressing. -/
theorem gotoff (base got symbol addend : Address) :
    base + got + (symbol + addend - got) = base + symbol + addend := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    _ = (base + symbol + addend) + (got + -got) := by ac_rfl
    _ = _ := by simp [BitVec.add_right_neg]

/-- A PLT stub's GOT-relative operand is invariant under the load base. -/
theorem plt_slot (base got slot : Address) :
    base + got + (slot - got) = base + slot := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    _ = (base + slot) + (got + -got) := by ac_rfl
    _ = _ := by simp [BitVec.add_right_neg]

end Parallel.LinkedI686
