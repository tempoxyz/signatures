import Parallel.CacheLiveArrays

namespace CacheopsRust.cache.parallelSign
open Aeneas.Std ParallelOnceRead

inductive AllocationSite where
  | xmss | fors | other
  deriving DecidableEq

/-- The byte extent requested at an allocator call. Its position in the
    trace identifies the allocation even if its address is reused. -/
structure Grant extends Extent where
  align : Nat
  site : AllocationSite
  deriving DecidableEq

inductive AllocOp where
  | grant (g : Grant)
  | free (stamp base : Nat)
  deriving DecidableEq

/-- Chronological trace, stored newest first. The live list is computed
    from allocator calls, including intervening unrelated reservations. -/
def liveGrants : List AllocOp → List (Nat × Grant)
  | [] => []
  | .grant g :: before => (before.length,g) :: liveGrants before
  | .free stamp _ :: before => (liveGrants before).filter fun item => item.1 != stamp

inductive AllocatorRun (bits : Nat) : List AllocOp → Prop where
  | start : AllocatorRun bits []
  | grant : AllocatorRun bits before → 0<g.bytes → g.base % g.align=0 →
      g.base+g.bytes≤min (2^bits) (Usize.max+1) → (∀ p ∈ liveGrants before, g.apart p.2.toExtent) →
      AllocatorRun bits (.grant g :: before)
  | free : AllocatorRun bits before → (∃ g, (stamp,g) ∈ liveGrants before ∧ g.base=base) →
      AllocatorRun bits (.free stamp base :: before)

def Granted (bits : Nat) (g : Grant) := 0<g.bytes ∧ g.base % g.align=0 ∧ g.base+g.bytes≤min (2^bits) (Usize.max+1)

theorem AllocatorRun.grants (run : AllocatorRun bits ops) : ∀ p∈liveGrants ops, Granted bits p.2 := by
  induction run with
  | start => simp [liveGrants]
  | grant _ size align bound _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨size,align,bound⟩
    · exact ih p old
  | free _ _ ih => exact fun p mem => ih p (List.mem_filter.mp mem).1

theorem AllocatorRun.disjoint (run : AllocatorRun bits ops) :
    (liveGrants ops).Pairwise (fun a b => a.2.apart b.2.toExtent) := by
  induction run with
  | start => exact .nil
  | grant _ _ _ _ separate ih => exact .cons separate ih
  | free _ _ ih => exact ih.filter _

/-- Evidence recorded at the allocation call and through the last read.
    Later calls may reuse an address once the identified grant ends. -/
structure Holds (ops : List AllocOp) (stamp : Nat) (g : Grant) : Prop where
  issued : ∃ earlier later, ops=later ++ .grant g :: earlier ∧ earlier.length=stamp ∧ ∀ base, .free stamp base ∉ later

theorem Holds.live (h : Holds ops stamp g) : (stamp,g) ∈ liveGrants ops := by
  obtain ⟨earlier,later,rfl,rfl,kept⟩ := h.issued
  clear h
  induction later with
  | nil => simp [liveGrants]
  | cons op tail ih =>
    have old := ih (fun base mem => kept base (List.mem_cons_of_mem _ mem))
    cases op with
    | grant => exact List.mem_cons_of_mem _ old
    | free stamp base =>
      apply List.mem_filter.mpr
      refine ⟨old,?_⟩
      simp only [bne_iff_ne]
      exact fun eq => kept base (List.mem_cons.mpr (.inl (congrArg (fun i => AllocOp.free i base) eq)))

theorem Holds.of_live (mem : (stamp,g) ∈ liveGrants ops) : Holds ops stamp g := by
  induction ops with
  | nil => simp [liveGrants] at mem
  | cons op tail ih =>
    have keep (old : (stamp,g) ∈ liveGrants tail) (unfreed : ∀ base, AllocOp.free stamp base ≠ op) :
        Holds (op::tail) stamp g := by
      obtain ⟨before,after,eq,atTick,kept⟩ := (ih old).issued
      exact ⟨before,op::after,congrArg (List.cons op) eq,atTick,
        fun base hit => (List.mem_cons.mp hit).elim (unfreed base) (kept base)⟩
    cases op with
    | grant new =>
      rcases List.mem_cons.mp mem with eq|old
      · cases eq
        exact ⟨tail,[],rfl,rfl,by simp⟩
      · exact keep old (by simp)
    | free i b =>
      obtain ⟨old,neq⟩ := List.mem_filter.mp mem
      have ne : stamp ≠ i := by simpa using neq
      exact keep old (fun _ eq => ne (AllocOp.free.inj eq).1)

private theorem live_at_cut (mem : (stamp,g) ∈ liveGrants (later++ops)) (issued : stamp<ops.length) :
    (stamp,g) ∈ liveGrants ops := by
  induction later with
  | nil => exact mem
  | cons op tail ih =>
    apply ih
    cases op with
    | grant =>
      rcases List.mem_cons.mp mem with eq|old
      · have impossible := congrArg Prod.fst eq
        simp at impossible
        omega
      · exact old
    | free => exact (List.mem_filter.mp mem).1

/-- A later legal deallocation through the retained pointer certifies that
    its generation was still live at any intervening readback. -/
theorem AllocatorRun.held_before_free
    (run : AllocatorRun bits (.free stamp base :: later ++ ops)) (issued : stamp<ops.length) :
    ∃ g, g.base=base ∧ Holds ops stamp g := by
  cases run with
  | free prior found =>
    obtain ⟨g,mem,atBase⟩ := found
    exact ⟨g,atBase,Holds.of_live (live_at_cut mem issued)⟩

/-- Physical address reuse gives a legal trace in which the new allocation
    is live at the same address as the old, and the first grant has ended. -/
theorem address_reuse :
    let first : Grant := ⟨⟨16,4⟩,4,.xmss⟩
    let next : Grant := ⟨⟨16,4⟩,4,.fors⟩
    let ops := [AllocOp.grant next,.free 0 16,.grant first]
    AllocatorRun 32 ops ∧ Holds ops 2 next ∧ ¬Holds ops 0 first := by
  dsimp only
  constructor
  · apply AllocatorRun.grant
    · apply AllocatorRun.free
      · exact .grant .start (by decide) (by decide) (by scalar_tac) (by simp [liveGrants])
      · exact ⟨_,List.mem_cons_self,rfl⟩
    · decide
    · decide
    · scalar_tac
    · simp [liveGrants]
  · exact ⟨Holds.of_live (by decide),fun h => (by decide : ¬(_ ∈ liveGrants _)) h.live⟩

theorem Holds.at_issue (h : Holds ops stamp g) : ops.reverse[stamp]?=some (.grant g) := by
  obtain ⟨earlier,later,rfl,rfl,_⟩ := h.issued
  simp [List.reverse_append,List.append_assoc]

/-- A trace ending at the read records the surviving grant. A trace that
    includes cleanup can instead identify its allocation and later free. -/
inductive GrantAtRead (bits : Nat) (ops : List AllocOp) (stamp : Nat) (g : Grant) : Prop where
  | retained : Holds ops stamp g → GrantAtRead bits ops stamp g
  | released (later : List AllocOp) : ops.reverse[stamp]?=some (.grant g) →
      AllocatorRun bits (.free stamp g.base :: later ++ ops) → GrantAtRead bits ops stamp g

theorem GrantAtRead.held (seen : GrantAtRead bits ops stamp g) : Holds ops stamp g := by
  cases seen with
  | retained h => exact h
  | released later allocated freed =>
    have bound : stamp<ops.length := by
      by_contra! bad
      rw [List.getElem?_eq_none (by simpa using bad)] at allocated
      contradiction
    obtain ⟨other,_,live⟩ := freed.held_before_free bound
    have atIssue := live.at_issue
    rw [allocated] at atIssue
    cases atIssue
    exact live

/-- The optimized count/stride multiplication uses machine-width arithmetic
    after a bound check against the largest signed allocation. -/
theorem checked_request (guard : count ≤ ((2^bits)/2-1)/stride) (positive : 0<stride)
    : (count*stride)%(2^bits)=count*stride := by
  have small := (Nat.le_div_iff_mul_le positive).mp guard
  apply Nat.mod_eq_of_lt
  have pow := Nat.pow_pos (a:=2) (by decide) (n:=bits)
  omega

/-- Power-of-two strides in the Apple objects use separate unsigned
    multiply-overflow and aligned-size tests. -/
theorem split_request_guard (stridePos : 0<stride) (alignPos : 0<align)
    (overflow : count≤(2^bits-1)/stride)
    (limit : (count*stride)%(2^bits)≤(2^bits)/2-align) :
    count≤((2^bits)/2-1)/stride := by
  have bound := (Nat.le_div_iff_mul_le stridePos).mp overflow
  have nonzero := Nat.pow_pos (a:=2) (by decide) (n:=bits)
  rw [Nat.mod_eq_of_lt (by omega)] at limit
  apply (Nat.le_div_iff_mul_le stridePos).mpr
  omega

structure CellReservation (bits : Nat) (site : AllocationSite) (ops : List AllocOp) (array : CellArray) (count bytes : Nat) where
  stamp : Nat
  align : Nat
  abi : checkCellABI array.layout array.stride bytes align=true
  empty : count=0 → array.base=align ∧ align≤Usize.max+1
  positive : 0<count → 0<array.stride ∧ count≤((2^bits)/2-1)/array.stride ∧
    GrantAtRead bits ops stamp ⟨⟨array.base,(count*array.stride)%(2^bits)⟩,align,site⟩

theorem CellReservation.live (r : CellReservation bits site ops array count bytes) (pos : 0<count) :
    (r.stamp, (⟨⟨array.base,count*array.stride⟩,r.align,site⟩ : Grant)) ∈ liveGrants ops := by
  obtain ⟨sz,guard,h⟩ := r.positive pos
  simpa only [checked_request guard sz] using h.held.live

def CellReservation.vector (r : CellReservation bits site ops array count bytes) (run : AllocatorRun bits ops) :
    VectorAllocation array count bytes ((liveGrants ops).map fun p => p.2.toExtent) := by
  let region : Extent := ⟨array.base,count*array.stride⟩
  have fit : 0<count → Granted bits ⟨region,r.align,site⟩ := fun pos => run.grants _ (r.live pos)
  refine ⟨r.align,r.abi,?_,?_,region,?_⟩
  · by_cases zero : count=0
    · simp [(r.empty zero).1]
    · exact (fit (Nat.pos_of_ne_zero zero)).2.1
  · by_cases zero : count=0
    · exact (r.empty zero).1 ▸ (r.empty zero).2
    · have bound := (fit (Nat.pos_of_ne_zero zero)).2.2
      change array.base+count*array.stride≤min (2^bits) (Usize.max+1) at bound
      omega
  · intro pos
    exact ⟨List.mem_map.mpr ⟨_,r.live pos,rfl⟩,rfl,Nat.le_refl _,(fit pos).2.2.trans (Nat.min_le_right _ _)⟩

inductive SizeCheck where
  | single | split

def SizeCheck.accepts (c : SizeCheck) (bits count stride align : Nat) : Prop :=
  match c with
  | .single => count≤((2^bits)/2-1)/stride
  | .split => count≤(2^bits-1)/stride ∧ (count*stride)%(2^bits)≤(2^bits)/2-align

instance (c : SizeCheck) (bits count stride align : Nat) : Decidable (c.accepts bits count stride align) := by
  cases c <;> unfold SizeCheck.accepts <;> infer_instance

structure VecHeader where
  capacity : Nat
  pointer : Nat
  length : Nat
  deriving DecidableEq

/-- The success arms of the emitted allocation, including the dangling
    pointer used for an empty Vec. On the positive arm the allocator is
    invoked with the actual product modulo the target word size. -/
def reserveHeader (c : SizeCheck) (bits count stride align : Nat) (allocate : Nat → Nat → Nat) :
    Option VecHeader :=
  if c.accepts bits count stride align then
    let size := (count*stride)%(2^bits)
    if size=0 then some ⟨0,align,count⟩
    else
      let ptr := allocate size align
      if ptr=0 then none else some ⟨count,ptr,count⟩
  else none

structure CompiledReservation (bits : Nat) (site : AllocationSite) (ops : List AllocOp)
    (array : CellArray) (count bytes : Nat) where
  stamp : Nat
  align : Nat
  alignment : align=4 ∨ align=8
  abi : checkCellABI array.layout array.stride bytes align=true
  stride : array.stride=bytes+align
  check : SizeCheck
  allocate : Nat → Nat → Nat
  returned : reserveHeader check bits count array.stride align allocate=some ⟨count,array.base,count⟩
  grant : let size := (count*array.stride)%(2^bits)
    size≠0 → allocate size align≠0 → GrantAtRead bits ops stamp ⟨⟨allocate size align,size⟩,align,site⟩

def CompiledReservation.vector (r : CompiledReservation bits site ops array count bytes) :
    CellReservation bits site ops array count bytes := by
  have got := r.returned
  unfold reserveHeader at got
  split at got
  next accepts =>
    have positiveAlign : 0<r.align := by rcases r.alignment with a|a <;> omega
    have stridePos : 0<array.stride := by rw [r.stride]; omega
    have sizeLimit : count≤((2^bits)/2-1)/array.stride := by
      cases c : r.check <;> simp only [c,SizeCheck.accepts] at accepts
      · exact accepts
      · exact split_request_guard stridePos positiveAlign accepts.1 accepts.2
    have product := checked_request sizeLimit stridePos
    refine ⟨r.stamp,r.align,r.abi,?_,?_⟩
    · rintro rfl
      simp at got
      have limit : 8≤Usize.max+1 := by scalar_tac
      exact ⟨got.symm,by rcases r.alignment with a|a <;> omega⟩
    · intro pos
      have nonzero : (count*array.stride)%(2^bits)≠0 :=
        by rw [product]; exact Nat.ne_of_gt (Nat.mul_pos pos stridePos)
      simp only [ite_eq_right (fun h => (nonzero h).elim)] at got
      split at got
      · contradiction
      next ptr =>
        have base := congrArg VecHeader.pointer (Option.some.inj got)
        have seen := r.grant nonzero ptr
        change r.allocate _ r.align = array.base at base
        rw [base] at seen
        exact ⟨stridePos,sizeLimit,seen⟩
  next => contradiction

/-- Both captured vector pointers come from allocator calls in one trace.
    The two allocation sites distinguish even equal-sized requests. -/
structure CapturedReservations (xmss fors : Nat) (out : PhysicalReturn N) where
  bits : Nat
  width : bits=32 ∨ bits=64
  ops : List AllocOp
  run : AllocatorRun bits ops
  xmssReservation : CompiledReservation bits .xmss ops out.xmss xmss N.val
  forsReservation : CompiledReservation bits .fors ops out.fors fors N.val

theorem CapturedReservations.geometry (r : CapturedReservations xmss fors out) : ArrayGeometry xmss fors out := by
  let x := r.xmssReservation.vector
  let f := r.forsReservation.vector
  refine ⟨(x.vector r.run).valid,(f.vector r.run).valid,?_⟩
  by_cases hx : xmss=0
  · exact .inl hx
  by_cases hf : fors=0
  · exact .inr (.inl hf)
  have xp := Nat.pos_of_ne_zero hx
  have fp := Nat.pos_of_ne_zero hf
  have dx := x.live xp
  have df := f.live fp
  have ne : (x.stamp,(⟨⟨out.xmss.base,xmss*out.xmss.stride⟩,x.align,.xmss⟩ : Grant)) ≠
      (f.stamp,(⟨⟨out.fors.base,fors*out.fors.stride⟩,f.align,.fors⟩ : Grant)) :=
    fun eq => AllocationSite.noConfusion (congrArg (fun pair : Nat × Grant => pair.2.site) eq)
  have pair := r.run.disjoint
  have symm {a b : Nat × Grant} (h : a.2.apart b.2.toExtent) : b.2.apart a.2.toExtent := h.symm
  let rel (a b : Nat × Grant) := a=b ∨ a.2.apart b.2.toExtent
  have both := List.Pairwise.forall_of_forall_of_flip (R:=rel) (fun _ _ => .inl rfl)
    (pair.imp (fun h => .inr h)) (pair.imp (fun h => .inr (symm h))) dx df
  have apart := both.resolve_left ne
  exact .inr (.inr apart)

end CacheopsRust.cache.parallelSign
