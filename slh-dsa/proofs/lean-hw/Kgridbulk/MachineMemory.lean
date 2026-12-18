import Kgridbulk.Top

namespace slhdsa.Kgridbulk.MachineMemory

/-- The low mask bits of a ZMM `vmovdqu64` select eight-byte lanes. -/
def Touches (rows : List (Nat × Nat)) (byte : Nat) : Prop :=
  ∃ row ∈ rows, ∃ lane : Fin 8, row.2.testBit lane.val = true ∧
    row.1 + 8 * lane.val ≤ byte ∧ byte < row.1 + 8 * (lane.val + 1)

private theorem five_mask (lane : Fin 8) : (31 : Nat).testBit lane.val = true ↔ lane.val < 5 := by
  fin_cases lane <;> decide

private theorem two_mask (lane : Fin 8) : (3 : Nat).testBit lane.val = true ↔ lane.val < 2 := by
  fin_cases lane <;> decide

private theorem lanes_window (base count byte : Nat) (bound : count ≤ 8) :
    (∃ lane : Fin 8, lane.val < count ∧ base + 8 * lane.val ≤ byte ∧ byte < base + 8 * (lane.val + 1)) ↔
      base ≤ byte ∧ byte < base + 8 * count := by
  constructor
  · rintro ⟨lane, live, low, high⟩
    omega
  · rintro ⟨low,high⟩
    let word := (byte - base) / 8
    have index : word < count := by dsimp [word]; omega
    exact ⟨⟨word, by omega⟩, index, by dsimp [word]; omega, by dsimp [word]; omega⟩

private theorem five_window (base byte : Nat) : Touches [(base,31)] byte ↔ base ≤ byte ∧ byte < base+40 := by
  simp only [Touches,List.mem_singleton,exists_eq_left,five_mask]
  exact lanes_window base 5 byte (by decide)

private theorem two_window (base byte : Nat) : Touches [(base,3)] byte ↔ base ≤ byte ∧ byte < base+16 := by
  simp only [Touches,List.mem_singleton,exists_eq_left,two_mask]
  exact lanes_window base 2 byte (by decide)

theorem cons_window (row : Nat × Nat) (rows : List (Nat × Nat)) (byte : Nat) :
    Touches (row :: rows) byte ↔ Touches [row] byte ∨ Touches rows byte := by
  simp only [Touches,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨w,same | later,lanes⟩
    · exact .inl ⟨w,same,lanes⟩
    · exact .inr ⟨w,later,lanes⟩
  · rintro (⟨w,same,lanes⟩ | ⟨w,later,lanes⟩)
    · exact ⟨w,.inl same,lanes⟩
    · exact ⟨w,.inr later,lanes⟩

theorem state_access (byte : Nat) :
    Touches [(0,31),(40,31),(80,31),(120,31),(160,31)] byte ↔ byte < 200 := by
  rw [cons_window,five_window,cons_window,five_window,cons_window,five_window,cons_window,five_window,five_window]
  omega

theorem block_access (byte : Nat) :
    Touches [(0,31),(40,31),(80,31),(120,3)] byte ↔ byte < 136 := by
  rw [cons_window,five_window,cons_window,five_window,cons_window,five_window,two_window]
  omega

/-- The emitted unsigned multiply-high and right shift divide a valid Rust
slice length by the SHAKE rate. The multiplier is the bit pattern in the
64-bit register. -/
theorem quotient (len : Nat) (valid : len < 9223372036854775808) :
    (len * 17361641481138401521 / 18446744073709551616) / 128 = len / 136 := by
  rw [Nat.div_div_eq_div_mul]
  change len * 17361641481138401521 / 2361183241434822606848 = len / 136
  omega

/-- The final LEA recomposes the high part rounded down to a multiple
of 128 and eight times the quotient. This is the loop's byte budget. -/
theorem loop_budget (len : Nat) (valid : len < 9223372036854775808) :
    let high := len * 17361641481138401521 / 18446744073709551616
    high / 128 * 128 + 8 * (high / 128) = len - len % 136 := by
  dsimp
  rw [quotient len valid]
  omega

theorem input_access_at (len blocks byte : Nat)
    (active : 136 ≤ (len - len % 136) - 136 * blocks)
    (touched : Touches [(0,31),(40,31),(80,31),(120,3)] byte) :
    136 * blocks + byte < len := by
  have offset := (block_access byte).mp touched
  omega

theorem round_table_access (pair byte : Nat) (active : pair < 12) (offset : byte < 16) :
    16 * pair + byte < 192 := by omega

end slhdsa.Kgridbulk.MachineMemory
