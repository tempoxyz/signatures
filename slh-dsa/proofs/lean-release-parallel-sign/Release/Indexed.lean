module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std Result
namespace SlhParallel.Indexed

variable {α β : Type}

/-- Logical result slots of an indexed collection, replacing the old buffer. -/
def collect (f : α → Result β) (xs : List α) : Result (alloc.vec.Vec β) := do
  let ys ← xs.mapM f
  if h : ys.length ≤ Usize.max then ok (alloc.vec.Vec.from ys h) else fail .panic

/-- A scheduler may choose arbitrary contiguous chunks and combine their
    results in a binary tree. No bound on the number of splits is needed. -/
inductive Partition (α : Type) where
  | chunk (xs : List α)
  | join (left right : Partition α)

def Partition.inputs : Partition α → List α
  | .chunk xs => xs
  | .join l r => l.inputs ++ r.inputs

def Partition.run (f : α → Result β) : Partition α → Result (List β)
  | .chunk xs => xs.mapM f
  | .join l r => do
    let a ← l.run f
    let b ← r.run f
    ok (a ++ b)

theorem run_eq_map (f : α → Result β) (p : Partition α) :
    p.run f = p.inputs.mapM f := by
  induction p with
  | chunk => rfl
  | join l r ihl ihr =>
    rw [Partition.run, Partition.inputs, List.mapM_append, ihl, ihr]
    rfl

theorem slots (f : α → Result β) (xs : List α) (ys : List β)
    (h : List.Forall₂ (fun x y => f x = ok y) xs ys) : xs.mapM f = ok ys := by
  induction h with
  | nil => rfl
  | cons hx _ ih => rw [List.mapM_cons, hx, ih, bind_tc_ok, bind_tc_ok]; rfl

theorem collect_slots (f : α → Result β) (xs : Slice α) (ys : List β)
    (h : List.Forall₂ (fun x y => f x = ok y) xs.val ys) :
    ∃ v, collect f xs.val = ok v ∧ v.val = ys := by
  have hl : ys.length ≤ Usize.max := h.length_eq ▸ xs.property
  refine ⟨alloc.vec.Vec.from ys hl, ?_, by simp⟩
  rw [collect, slots _ _ _ h]
  rw [bind_ok, dite_eq_left hl]

end SlhParallel.Indexed
