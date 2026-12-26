import Parallel.CacheCopyOperands

namespace ParallelCached.CopyProgram

/-- Register transfers projected from an initializer's ordinary payload loads
    and stores. Each list is in memory byte order for the target. -/
inductive Transfer (width : Nat) where
  | load (reg : Nat) (input : List (Fin width))
  | store (reg : Nat) (output : List (Fin width))
  | kill (reg : Nat)
  | clear

abbrev Registers (α : Type) := Nat → Option (List α)
abbrev Writes (width : Nat) (α : Type) := List (List (Fin width × α))

def install (regs : Registers α) (reg : Nat) (v : Option (List α)) : Registers α :=
  fun r => if r=reg then v else regs r

def transfers (input : Fin width → α) : List (Transfer width) → Registers α → Option (Writes width α)
  | [], _ => some []
  | .load r bytes :: rest, regs => transfers input rest (install regs r (some (bytes.map input)))
  | .store r dest :: rest, regs => do
    let src ← regs r
    if src.length ≠ dest.length then none else
      let tail ← transfers input rest regs
      some (dest.zip src :: tail)
  | .kill r :: rest, regs => transfers input rest (install regs r none)
  | .clear :: rest, _ => transfers input rest (fun _ => none)

def mapWrites (f : α → β) (writes : Writes width α) : Writes width β :=
  writes.map (List.map fun p => (p.1,f p.2))

private theorem zip_map (dest : List (Fin width)) (src : List α) (f : α → β) :
    dest.zip (src.map f) = (dest.zip src).map (fun p => (p.1,f p.2)) := by
  induction dest generalizing src with
  | nil => simp
  | cons d ds ih => cases src <;> simp [ih]

/-- Successful symbolic replay determines every concrete store for arbitrary
    payload bytes and arbitrary values in registers not yet initialized by
    this copy. A read of an unknown register cannot certify a transfer. -/
theorem transfers_sound {code : List (Transfer width)} {symbols : Registers (Fin width)}
    {ops : Operands width} (ok : transfers id code symbols = some ops)
    (input : Fin width → α) (regs : Registers α)
    (rel : ∀ r v, symbols r=some v → regs r=some (v.map input)) :
    transfers input code regs = some (mapWrites input ops) := by
  induction code generalizing symbols ops regs with
  | nil =>
    obtain rfl := Option.some.inj ok
    rfl
  | cons ins rest ih =>
    cases ins with
    | clear => exact ih ok _ (by simp)
    | load r bytes =>
      apply ih ok
      intro j v h
      by_cases same : j=r <;> simp_all [install]
    | kill r =>
      apply ih ok
      intro j v h
      by_cases same : j=r <;> simp_all [install]
    | store r dest =>
      cases val : symbols r with
      | none => simp [transfers,val] at ok
      | some v =>
        by_cases size : v.length=dest.length
        · cases tail : transfers id rest symbols with
          | none => simp [transfers,val,tail] at ok
          | some remaining =>
            have eq : dest.zip v :: remaining = ops := by simpa [transfers,val,size,tail] using ok
            subst ops
            simp [transfers,rel _ _ val,size,ih tail regs rel,mapWrites,zip_map]
        · simp [transfers,val,size] at ok

def decodedOperands (code : List (Transfer width)) : Operands width :=
  (transfers id code (fun _ => none)).getD []

def accepts (code : List (Transfer width)) : Bool :=
  (transfers id code (fun _ => none)).any checkOperands

theorem accepted {code : List (Transfer width)} (ok : accepts code = true) :
    transfers id code (fun _ => none) = some (decodedOperands code) ∧
      checkOperands (decodedOperands code) = true := by
  cases ran : transfers id code (fun _ => none) with
  | none => simp [accepts,ran] at ok
  | some ops => simpa [accepts,decodedOperands,ran] using ok

theorem accepted_stores {code : List (Transfer width)} (ok : accepts code = true)
    (input : Fin width → α) (regs : Registers α) :
    transfers input code regs = some (mapWrites input (decodedOperands code)) :=
  transfers_sound (accepted ok).1 input regs (by simp)

/-- A paired machine store has two operand rows at the same instruction. -/
abbrev StoreSite := Nat × Nat

/-- Each byte selected from a register is tagged with the instruction and
    operand row that wrote it. The ordering within each row is memory order. -/
def laneStores (sites : List StoreSite) (writes : Writes width α) (lane : Fin width) :
    List (StoreSite × α) :=
  (sites.zip writes).flatMap fun (site,row) =>
    row.filterMap fun (dest,v) => if dest = lane then some (site,v) else none

private theorem laneStores_map (sites : List StoreSite) (writes : Writes width α) (f : α → β)
    (lane : Fin width) :
    laneStores sites (mapWrites f writes) lane =
      (laneStores sites writes lane).map (fun (site,v) => (site,f v)) := by
  induction sites generalizing writes with
  | nil => simp [laneStores]
  | cons site rest ih =>
    cases writes with
    | nil => simp [mapWrites,laneStores]
    | cons row rows =>
      have one : (row.map (fun p => (p.1,f p.2))).filterMap
          (fun (dest,v) => if dest = lane then some (site,v) else none) =
          (row.filterMap (fun (dest,v) => if dest = lane then some (site,v) else none)).map
            (fun (s,v) => (s,f v)) := by
        induction row with
        | nil => rfl
        | cons p ps prior =>
          rcases p with ⟨dest,v⟩
          by_cases same : dest = lane <;> simp [same,prior]
      simpa [laneStores,mapWrites,one] using congrArg
        ((row.map (fun p => (p.1,f p.2))).filterMap
          (fun (dest,v) => if dest = lane then some (site,v) else none) ++ ·) (ih rows)

def checkSites (sites : List StoreSite) (ops : Operands width) : Bool :=
  (sites.length == ops.length) && sites.Nodup && (List.finRange width).all fun lane =>
    match laneStores sites ops lane with
    | [(_,src)] => src == lane
    | _ => false

/-- At every byte offset the decoded stores write exactly once, at a
    determined instruction and operand, with the corresponding input byte. -/
theorem accepted_lane_site {code : List (Transfer width)} {sites : List StoreSite}
    (ok : accepts code = true) (checked : checkSites sites (decodedOperands code) = true)
    (lane : Fin width) :
    ∃ site, ∀ (input : Fin width → α) (regs : Registers α),
      ∃ writes, transfers input code regs = some writes ∧ laneStores sites writes lane = [(site,input lane)] := by
  have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 lane (List.mem_finRange lane)
  cases row : laneStores sites (decodedOperands code) lane with
  | nil => simp [row] at each
  | cons head tail =>
    obtain ⟨site,src⟩ := head
    cases tail with
    | cons => simp [row] at each
    | nil =>
      have eq : src = lane := by simpa [row] using each
      subst src
      refine ⟨site,fun input regs => ⟨_,accepted_stores ok input regs,?_⟩⟩
      rw [laneStores_map,row]
      rfl

end ParallelCached.CopyProgram
