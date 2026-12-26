import Init.Data.List.Lemmas
import Lean.Elab.Tactic

namespace ParallelCached.CopyProgram

/-- Payload byte offsets supplied to each memory write, in machine order. -/
abbrev Program (width : Nat) := List (List (Fin width))

def check (program : Program width) : Bool :=
  (List.finRange width).all fun lane => program.any fun lanes => lanes.contains lane

theorem covers (program : Program width) (checked : check program = true) (lane : Fin width) :
    ∃ (n : Nat) (h : n < program.length), lane ∈ program[n] := by
  have any := List.all_eq_true.mp checked lane (List.mem_finRange lane)
  obtain ⟨lanes,mem,has⟩ := List.any_eq_true.mp any
  obtain ⟨n,bound,atPC⟩ := List.mem_iff_getElem.mp mem
  exact ⟨n,bound,by simpa [atPC] using List.contains_iff_mem.mp has⟩

end ParallelCached.CopyProgram
