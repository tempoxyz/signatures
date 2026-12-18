module

public import Mathlib.Data.List.Nodup

@[expose] public section

namespace ParallelPool.SlotRouting

variable {Slot : Type}

/-- Thread creation visits the vector in order and permanently stops on its
first failed spawn. `canSpawn` is the result observed for each attempted slot. -/
def spawnedSlots (canSpawn : Slot → Bool) (slots : List Slot) : List Slot :=
  slots.takeWhile canSpawn

/-- A claimed dispatch publishes to the prefix selected by the caller's
request and the successfully spawned count. The caller runs separately. -/
def issuedSlots (limit : Nat) (slots spawned : List Slot) : List Slot :=
  slots.take (min (limit-1) spawned.length)

private theorem spawned_prefix (canSpawn : Slot → Bool) (slots : List Slot) :
    slots.take (spawnedSlots canSpawn slots).length = spawnedSlots canSpawn slots := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    change rest.take (rest.takeWhile canSpawn).length = rest.takeWhile canSpawn at ih
    cases success : canSpawn slot <;> simp [spawnedSlots, success, ih]

/-- The dispatch and the spawn loop use the same slot at every selected
worker index. Every selected slot is backed by a successful spawn. -/
theorem issued_prefix (canSpawn : Slot → Bool) (slots : List Slot) (limit : Nat) :
    issuedSlots limit slots (spawnedSlots canSpawn slots) = (spawnedSlots canSpawn slots).take (limit-1) := by
  unfold issuedSlots
  rw [← List.take_take, spawned_prefix]

/-- Distinct slot allocations imply that only one launched helper is
addressed at any issued index. The empty prefix has no helper identities. -/
theorem issued_identities (canSpawn : Slot → Bool) (slots : List Slot) (limit : Nat) (unique : slots.Nodup) :
    let spawned := spawnedSlots canSpawn slots
    let issued := issuedSlots limit slots spawned
    issued.Nodup ∧ issued.length = min (limit-1) spawned.length ∧
      ∀ w : Nat, issued[w]? = if w < limit-1 then spawned[w]? else none := by
  have spawnedUnique : (spawnedSlots canSpawn slots).Nodup := by
    rw [← spawned_prefix canSpawn slots]
    exact unique.sublist (List.take_sublist _ _)
  simp only
  rw [issued_prefix]
  exact ⟨spawnedUnique.sublist (List.take_sublist _ _), List.length_take, fun w => List.getElem?_take⟩

/-- Index zero is the caller, and the index used by the callback trace for
helper `w` refers to the Arc cloned by the spawn loop at index `w`. -/
theorem callback_slot (canSpawn : Slot → Bool) (slots : List Slot) (limit w : Nat) :
    let spawned := spawnedSlots canSpawn slots
    let callbacks := (none : Option Slot) :: (issuedSlots limit slots spawned).map some
    callbacks[w+1]? = if w < limit-1 then spawned[w]?.map some else none := by
  simp only [List.getElem?_cons_succ, List.getElem?_map, issued_prefix, List.getElem?_take]
  split <;> rfl

end ParallelPool.SlotRouting
