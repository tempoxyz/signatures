import Parallel.CacheCopyProgram

namespace ParallelCached.CopyProgram

/-- Each decoded payload write names its destination and the symbolic input byte
    held in the corresponding register lane. -/
abbrev Operands (width : Nat) := List (List (Fin width × Fin width))

def destinations (ops : Operands width) : Program width :=
  ops.map (List.map Prod.fst)

def checkOperands (ops : Operands width) : Bool :=
  check (destinations ops) && ops.all (fun row => row.all (fun p => p.1 == p.2))

theorem operands_sound {ops : Operands width} (ok : checkOperands ops = true) :
    check (destinations ops) = true ∧
    ∀ row ∈ ops, ∀ dest src, (dest,src) ∈ row → dest = src := by
  obtain ⟨cover,rows⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨cover,?_⟩
  intro row has dest src lane
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp rows row has) (dest,src) lane)

/-- The value held by the decoded instruction agrees with the indexed
    payload for every input, including inputs containing repeated bytes. -/
theorem store_value {ops : Operands width} (ok : checkOperands ops = true)
    (row : List (Fin width × Fin width)) (has : row ∈ ops) (input : Fin width → α) :
    row.map (fun p => input p.2) = row.map (fun p => input p.1) := by
  apply List.map_congr_left
  intro p member
  rw [(operands_sound ok).2 row has p.1 p.2 member]

end ParallelCached.CopyProgram
