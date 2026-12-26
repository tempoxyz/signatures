import Parallel.CacheSha2Queue
import Mathlib.Data.List.Nodup

namespace CacheopsRust.cache.parallelSign.shakePlan

/-- An active SHAKE group emits one small ticket and one ticket for each
remaining authentication height. Column zero is the selected secret. -/
inductive GroupJob where
  | small (first active cut : Nat)
  | level (first active height : Nat)
  deriving DecidableEq

def groupJobs (first active cut height : Nat) : List GroupJob :=
  .small first active cut ::
    (List.range' cut (height-cut)).map (.level first active)

def forsSlot (base stride first : Nat) (coord : Nat × Nat) : Nat :=
  base+(first+coord.1)*stride+coord.2

/-- SIMD writes the low columns in column-major order. The scalar fallback
writes all low columns of one tree before advancing to the next tree. -/
def destinations (simd : Bool) (base height : Nat) : GroupJob → List Nat
  | .small first active cut =>
    let lanes := List.range active
    let cols := List.range (cut+1)
    let pos := forsSlot base (height+1) first
    if simd then (cols.product lanes).map (fun (c,l) => pos (l,c))
    else (lanes.product cols).map pos
  | .level first active h =>
    (List.range active).map fun lane => forsSlot base (height+1) first (lane,h+1)

private theorem transpose (xs ys : List Nat) (hx : xs.Nodup) (hy : ys.Nodup) :
    ((ys.product xs).map Prod.swap).Perm (xs.product ys) := by
  apply (List.perm_ext_iff_of_nodup ((hy.product hx).map Prod.swap_injective) (hx.product hy)).mpr
  rintro ⟨x,y⟩
  simp [and_comm]

private theorem group_columns (simd : Bool) (base first active cut height : Nat)
    (split : cut≤height) :
    ((groupJobs first active cut height).flatMap (destinations simd base height)).Perm
      (((List.range active).product (List.range (height+1))).map (forsSlot base (height+1) first)) := by
  let lanes := List.range active
  let cols := List.range (cut+1)
  let high := List.range' (cut+1) (height-cut)
  let pos := forsSlot base (height+1) first
  have last : cols++high=List.range (height+1) := by
    have cover : cut+1+(height-cut)=height+1 := by omega
    simpa [cols,high,List.range_eq_range',cover] using (@List.range'_append 0 (cut+1) (height-cut) 1)
  have upper :
      ((List.range' cut (height-cut)).map (.level first active)).flatMap (destinations simd base height) =
        (high.product lanes).map (fun (c,l) => pos (l,c)) := by
    rw [List.flatMap_map]
    simp [List.product,high,lanes,pos,destinations,List.range'_eq_map_range,
      List.flatMap_map,List.map_flatMap,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [groupJobs,List.flatMap_cons,upper,←last]
  have higher : ((high.product lanes).map (fun (c,l) => pos (l,c))).Perm
      ((lanes.product high).map pos) := by
    simpa [List.map_map,Function.comp_def,Prod.swap] using
      (transpose lanes high List.nodup_range (List.nodup_range' 1)).map pos
  have lower : (destinations simd base height (.small first active cut)).Perm
      ((lanes.product cols).map pos) := by
    cases simd
    · exact .refl _
    · simpa [List.map_map,Function.comp_def,Prod.swap,lanes,cols,pos,destinations] using
        (transpose lanes cols List.nodup_range List.nodup_range).map pos
  refine (lower.append higher).trans ?_
  rw [←List.map_append]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.product ?_)).mpr
  · rintro ⟨l,c⟩
    simp only [List.mem_append,List.mem_product]
    aesop
  · apply List.nodup_append'.mpr
    refine ⟨List.nodup_range.product List.nodup_range,List.nodup_range.product (List.nodup_range' 1),?_⟩
    rintro ⟨l,c⟩ low upper
    have lowCol := (List.mem_product.mp low).2
    have highCol := (List.mem_product.mp upper).2
    simp [cols,high,List.mem_range'_1] at lowCol highCol
    omega
  · rw [last]
    exact List.nodup_range

private theorem row_slots (base first active stride : Nat) :
    ((List.range active).product (List.range stride)).map (forsSlot base stride first) =
      List.range' (base+first*stride) (active*stride) := by
  induction active with
  | zero => simp [List.product]
  | succ active ih =>
    simp only [List.range_succ,List.product,List.flatMap_append,List.flatMap_singleton,
      List.map_append,List.map_map,Function.comp_def] at ih ⊢
    rw [ih,Nat.succ_mul]
    have row : (List.range stride).map (fun c => forsSlot base stride first (active,c)) =
        List.range' (base+first*stride+active*stride) stride := by
      simp [forsSlot,List.range'_eq_map_range,Nat.add_mul,Nat.add_assoc]
    rw [row]
    simp

/-- Every active lane and field appears exactly once even in the last
partially occupied group. This holds for both physical write orders. -/
theorem group_ownership (simd : Bool) (base first active cut height : Nat) (split : cut≤height) :
    ((groupJobs first active cut height).flatMap (destinations simd base height)).Perm
      (List.range' (base+first*(height+1)) (active*(height+1))) :=
  (group_columns simd base first active cut height split).trans (row_slots _ _ _ _ ▸ .refl _)

/-- Group traversal starts at the first undecided tree and advances by the
actual live lane count. That count is the configured width except at the end. -/
def groupedJobs (width : Nat) (positive : 0<width) (first remaining cut height : Nat) :
    List GroupJob :=
  if _live : 0<remaining then
    let active := min remaining width
    groupJobs first active cut height ++
      groupedJobs width positive (first+active) (remaining-active) cut height
  else []
termination_by remaining
decreasing_by
  have activePositive : 0<min remaining width := Nat.lt_min.mpr ⟨_live,positive⟩
  omega

/-- A queue of grouped SHAKE tickets owns exactly a contiguous range of FORS
cells. The theorem quantifies over the scalar, three-lane and eight-lane
choices, including all partial final groups. -/
theorem grouped_ownership (simd : Bool) (base width : Nat) (positive : 0<width)
    (first remaining cut height : Nat) (split : cut≤height) :
    ((groupedJobs width positive first remaining cut height).flatMap (destinations simd base height)).Perm
      (List.range' (base+first*(height+1)) (remaining*(height+1))) := by
  induction remaining using Nat.strong_induction_on generalizing first with
  | ind remaining ih =>
    rw [groupedJobs]
    split
    · rename_i live
      let active := min remaining width
      have less : remaining-active<remaining := by
        have pos : 0<active := Nat.lt_min.mpr ⟨live,positive⟩
        omega
      have add : active+(remaining-active)=remaining :=
        Nat.add_sub_of_le (Nat.min_le_left ..)
      rw [List.flatMap_append]
      apply ((group_ownership simd base first active cut height split).append
        (ih _ less (first+active))).trans
      rw [Nat.add_mul,←Nat.add_assoc]
      simpa only [Nat.one_mul,←Nat.add_mul,add] using
        (List.Perm.of_eq (@List.range'_append (base+first*(height+1))
          (active*(height+1)) ((remaining-active)*(height+1)) 1))
    · rename_i none
      have zero : remaining=0 := by omega
      simp [zero]

def queueSlots (simd : Bool) (base height : Nat) : Sum plan.Entry GroupJob → List Nat
  | .inl entry => [entry.2.2.2]
  | .inr job => destinations simd base height job

/-- Every grouped ticket carries an in-range, nonempty group. For an upper
ticket its height belongs to the part omitted by the small ticket. -/
theorem grouped_bounds (width : Nat) (positive : 0<width) (first remaining cut height : Nat)
    {job : GroupJob} (issued : job ∈ groupedJobs width positive first remaining cut height) :
    match job with
    | .small start active stop =>
      first≤start ∧ 0<active ∧ active≤width ∧ start+active≤first+remaining ∧ stop=cut
    | .level start active h =>
      first≤start ∧ 0<active ∧ active≤width ∧ start+active≤first+remaining ∧ cut≤h ∧ h<height := by
  induction remaining using Nat.strong_induction_on generalizing first with
  | ind remaining ih =>
    rw [groupedJobs] at issued
    split at issued
    · rename_i live
      let active := min remaining width
      have positiveActive : 0<active := Nat.lt_min.mpr ⟨live,positive⟩
      have atMost : active≤remaining := Nat.min_le_left ..
      have cap : active≤width := Nat.min_le_right ..
      rcases List.mem_append.mp issued with here|later
      · simp only [groupJobs,List.mem_cons,List.mem_map,List.mem_range'_1] at here
        rcases here with rfl|⟨h,⟨start,stop⟩,rfl⟩
        · exact ⟨Nat.le_refl _,positiveActive,cap,by omega,rfl⟩
        · exact ⟨Nat.le_refl _,positiveActive,cap,by omega,start,by omega⟩
      · have rest := ih _ (show remaining-active<remaining by omega) (first+active) later
        cases job <;> obtain ⟨above,nonempty,within,endAt,other⟩ := rest <;>
          exact ⟨by omega,nonempty,within,by omega,other⟩
    · simp at issued

/-- The grouped FORS and shared XMSS planners partition the two adjacent
allocations after any permutation of their tickets. -/
theorem queue_ownership (simd : Bool) (hp layers height trees cut width : Nat)
    (positive : 0<width) (split : cut≤height) (queue : List (Sum plan.Entry GroupJob))
    (sort : queue.Perm ((plan.rows hp layers).map Sum.inl ++
      (groupedJobs width positive 0 trees cut height).map Sum.inr)) :
    (queue.flatMap (queueSlots simd (layers*hp) height)).Perm
      (List.range (layers*hp+trees*(height+1))) := by
  let base := layers*hp
  have xmss : (plan.rows hp layers).map (fun entry => entry.2.2.2)=List.range base := by
    simpa [plan.rows,plan.expected,List.product,List.map_flatMap,List.map_map,Function.comp_def,
      forsSlot,base,List.range_eq_range'] using row_slots 0 0 layers hp
  have perm := sort.flatMap (f:=queueSlots simd base height) (g:=queueSlots simd base height)
    (fun _ _ => .refl _)
  simp only [List.flatMap_append,List.flatMap_map,Function.comp_def,queueSlots] at perm
  have flattenXmss :
      (plan.rows hp layers).flatMap (fun entry => [entry.2.2.2])=List.range base := by
    rw [←xmss]
    generalize plan.rows hp layers=rows
    induction rows with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [flattenXmss] at perm
  have fors := grouped_ownership simd base width positive 0 trees cut height split
  simp only [Nat.zero_mul,Nat.add_zero] at fors
  apply (perm.trans ((List.Perm.refl _).append fors)).trans
  apply List.Perm.of_eq
  simpa only [List.range_eq_range',Nat.one_mul,Nat.zero_add] using
    (@List.range'_append 0 base (trees*(height+1)) 1)

end CacheopsRust.cache.parallelSign.shakePlan
