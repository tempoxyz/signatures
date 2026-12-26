import Parallel.CachePhysicalRuntime

namespace CacheopsRust.cache.parallelSign
open Aeneas.Std ParallelOnceRead

/-- One allocation generation. The two vectors can hold fewer initialized
    records than their capacities and an allocator can reuse a freed address. -/
structure Extent where
  base : Nat
  bytes : Nat
  deriving DecidableEq

def Extent.apart (a b : Extent) : Prop :=
  a.base+a.bytes ≤ b.base ∨ b.base+b.bytes ≤ a.base

inductive Allocations : List Extent → Prop where
  | empty : Allocations []
  | reserve (prior : Allocations live) (fresh : ∀ b ∈ live, a.apart b) : Allocations (a::live)
  | free (prior : Allocations (left ++ a::right)) : Allocations (left ++ right)

theorem Allocations.disjoint (ran : Allocations live) : live.Pairwise Extent.apart := by
  induction ran with
  | empty => exact .nil
  | reserve _ fresh ih => exact .cons fresh ih
  | free _ ih => exact ih.sublist ((List.Sublist.cons _ (List.Sublist.refl _)).append_left _)

/-- Static fields recovered from the optimized constructor, getter and
    allocation-layout probes. -/
def checkCellABI (layout : Layout) (stride bytes align : Nat) : Bool :=
  decide (layout.bytes = bytes ∧ layout.separate ∧
    layout.flag + layout.flagBytes ≤ stride ∧ layout.payload + layout.bytes ≤ stride ∧
    (layout.flagBytes = 4 ∨ layout.flagBytes = 8) ∧ layout.flag % layout.flagBytes = 0 ∧
    align % layout.flagBytes = 0 ∧ stride % layout.flagBytes = 0)

structure VectorAllocation (array : CellArray) (count bytes : Nat) (live : List Extent) where
  align : Nat
  abi : checkCellABI array.layout array.stride bytes align = true
  aligned : array.base % align = 0
  representable : array.base ≤ Usize.max+1
  region : Extent
  installed : 0<count → region ∈ live ∧ region.base = array.base ∧
    count*array.stride ≤ region.bytes ∧ region.base+region.bytes ≤ Usize.max+1

theorem VectorAllocation.valid (v : VectorAllocation array count bytes live) : array.Valid count bytes := by
  obtain ⟨size,separate,flag,payload,width,offset,alignment,stride⟩ := of_decide_eq_true v.abi
  have base : array.base % array.layout.flagBytes = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_iff_mod_eq_zero.mpr alignment).trans (Nat.dvd_iff_mod_eq_zero.mpr v.aligned))
  refine ⟨size,separate,flag,payload,?_,width,?_,stride⟩
  · cases count with
    | zero => simpa using v.representable
    | succ n =>
      obtain ⟨_,atBase,space,endAddr⟩ := v.installed (Nat.zero_lt_succ _)
      omega
  · simp [Nat.add_mod,base,offset]

structure CapturedArrays (xmss fors : Nat) (out : PhysicalReturn N) where
  live : List Extent
  allocations : Allocations live
  x : VectorAllocation out.xmss xmss N.val live
  f : VectorAllocation out.fors fors N.val live
  /-- The signer allocates FORS after XMSS. The list keeps surviving
      reservations in reverse order, even when other allocations intervene. -/
  issued : 0<xmss → 0<fors → ∃ later between earlier,
    live = later ++ f.region :: (between ++ x.region :: earlier)

theorem CapturedArrays.geometry (r : CapturedArrays xmss fors out) : ArrayGeometry xmss fors out := by
  refine ⟨r.x.valid,r.f.valid,?_⟩
  by_cases hx : xmss = 0
  · exact .inl hx
  by_cases hf : fors = 0
  · exact .inr (.inl hf)
  have xp := Nat.pos_of_ne_zero hx
  have fp := Nat.pos_of_ne_zero hf
  obtain ⟨_,xb,xsize,_⟩ := r.x.installed xp
  obtain ⟨_,fb,fsize,_⟩ := r.f.installed fp
  obtain ⟨later,between,earlier,ordered⟩ := r.issued xp fp
  have all := r.allocations.disjoint
  rw [ordered] at all
  have rest := (List.pairwise_append.mp all).2.1
  have apart := (List.pairwise_cons.mp rest).1 r.x.region (by simp)
  unfold Extent.apart at apart
  omega

end CacheopsRust.cache.parallelSign
