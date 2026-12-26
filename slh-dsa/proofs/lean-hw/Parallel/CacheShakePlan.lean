import Parallel.CacheShakeGeometry

open Aeneas Aeneas.Std Result ControlFlow
namespace CacheopsRust.cache.parallelSign.shakePlan

inductive Job where
  | Xmss (layer : Usize) (height : U32) (slot : Usize)
  | ForsGroupLevel (first active : Usize) (height : U32)
  | ForsGroupSmall (first active : Usize) (smallEnd : U32)

/-- [slhdsa::cache::shake_ops::sign_parallel]: loop body 4:
    Source: 'src/cache.rs', lines 1620:12-1630:13 -/
@[rust_loop_body]
def highs.body
  (first : Std.Usize) (active : Std.Usize)
  (iter : core.ops.range.Range Std.U32)
  (weighted_jobs : alloc.vec.Vec (Std.U64 ×
  Job)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    (Std.U64 × Job))) (alloc.vec.Vec (Std.U64 ×
    Job)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done weighted_jobs)
  | some h =>
    let i ← 1#u64 <<< h
    let weight ← i * 3#u64
    let weighted_jobs1 ←
      alloc.vec.Vec.push weighted_jobs (weight,
        Job.ForsGroupLevel first active h)
    ok (cont (iter1, weighted_jobs1))

/-- [slhdsa::cache::shake_ops::sign_parallel]: loop 4:
    Source: 'src/cache.rs', lines 1620:12-1630:13 -/
@[rust_loop]
def highs
  (iter : core.ops.range.Range Std.U32)
  (weighted_jobs : alloc.vec.Vec (Std.U64 ×
  Job)) (first : Std.Usize) (active : Std.Usize)
  :
  Result (alloc.vec.Vec (Std.U64 × Job))
  := do
  loop
    (fun (iter1, weighted_jobs1) =>
      highs.body first active iter1
      weighted_jobs1)
    (iter, weighted_jobs)

/-- [slhdsa::cache::shake_ops::sign_parallel]: loop body 3:
    Source: 'src/cache.rs', lines 1609:8-1631:9 -/
@[rust_loop_body]
def groups.body
  (i : Std.U32) (i1 : Std.U32) (group_w : Std.Usize) (small_end : Std.U32)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (weighted_jobs : alloc.vec.Vec (Std.U64 ×
  Job)) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec (Std.U64 ×
    Job))) (alloc.vec.Vec (Std.U64 ×
    Job)))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done weighted_jobs)
  | some first =>
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i2 - first
    let active ← lift (core.cmp.impls.OrdUsize.min i3 group_w)
    let i4 ← 1#u64 <<< small_end
    let small_weight ← i4 * 3#u64
    let weighted_jobs1 ←
      alloc.vec.Vec.push weighted_jobs (small_weight,
        Job.ForsGroupSmall first active
        small_end)
    let weighted_jobs2 ←
      highs
        { start := small_end, «end» := i } weighted_jobs1 first active
    ok (cont (iter1, weighted_jobs2))

/-- [slhdsa::cache::shake_ops::sign_parallel]: loop 3:
    Source: 'src/cache.rs', lines 1609:8-1631:9 -/
@[rust_loop]
def groups
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (i : Std.U32) (i1 : Std.U32) (group_w : Std.Usize)
  (weighted_jobs : alloc.vec.Vec (Std.U64 ×
  Job)) (small_end : Std.U32) :
  Result (alloc.vec.Vec (Std.U64 × Job))
  := do
  loop
    (fun (iter1, weighted_jobs1) => groups.body i
      i1 group_w small_end iter1 weighted_jobs1)
    (iter, weighted_jobs)

/-- Project the operands that determine FORS ownership. -/
def view : U64 × Job → Sum plan.Entry GroupJob
  | (w,.Xmss j h dest) => .inl (w.val,j.val,h.val,dest.val)
  | (_,.ForsGroupSmall first active cut) => .inr (.small first.val active.val cut.val)
  | (_,.ForsGroupLevel first active h) => .inr (.level first.val active.val h.val)

private theorem highs_spec (first active : Usize) (a cut : U32)
    (init : alloc.vec.Vec (U64 × Job)) (height : a.val≤14) (split : cut.val≤a.val)
    (room : init.length+(a.val-cut.val)≤Usize.max) :
    highs ⟨cut,a⟩ init first active ⦃ jobs =>
      jobs.length=init.length+(a.val-cut.val) ∧
      jobs.val.map view=init.val.map view ++
        (List.range' cut.val (a.val-cut.val)).map (fun h => Sum.inr (.level first.val active.val h)) ⦄ := by
  unfold highs
  apply loop.spec_decr_nat (measure := fun q : core.ops.range.Range U32 × alloc.vec.Vec (U64 × Job) =>
    a.val-q.1.start.val)
    (inv := fun q => q.1.end=a ∧ cut.val≤q.1.start.val ∧ q.1.start.val≤a.val ∧
      q.2.length=init.length+(q.1.start.val-cut.val) ∧
      q.2.val.map view=init.val.map view ++
        (List.range' cut.val (q.1.start.val-cut.val)).map (fun h => Sum.inr (.level first.val active.val h)))
  · rintro ⟨it,cur⟩ ⟨last,lower,upper,len,prior⟩
    simp only at last lower upper len prior ⊢
    unfold highs.body
    by_cases more : it.start.val<a.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec it (by rw [last];exact more) as ⟨_,next,tag,inc,ends⟩
      simp only [tag]
      step as ⟨power,shifted,_⟩
      have bound := Nat.pow_le_pow_right (by decide : 0<2) (show it.start.val≤14 by omega)
      have value : power.val=2^it.start.val := by
        rw [shifted,Nat.one_shiftLeft,Nat.mod_eq_of_lt]
        rw [U64.size_eq]
        omega
      step as ⟨weight,_⟩
      step with alloc.vec.Vec.push_spec cur (weight,Job.ForsGroupLevel first active it.start) (by
        change cur.length<Usize.max
        omega) as ⟨out,pushed⟩
      refine ⟨ends.trans last,by omega,by omega,?_,?_,by omega⟩
      · change out.val.length=_
        rw [pushed,List.length_append]
        change cur.length+1=_
        omega
      · have sub : next.start.val-cut.val=(it.start.val-cut.val)+1 := by omega
        have row : cut.val+(it.start.val-cut.val)=it.start.val := by omega
        simp [pushed,prior,sub,List.range'_concat,row,view,List.append_assoc]
    · step with core.iter.range.IteratorRange.next_U32_none_spec it (by rw [last];omega) as ⟨_,_,tag,_⟩
      simpa [tag,step_simps,show it.start.val=a.val by omega] using And.intro len prior
  · exact ⟨rfl,Nat.le_refl _,split,by simp,by simp⟩

private theorem tree_count_cast (k : U32) (trees : k.val≤35) :
    (UScalar.cast .Usize k).val=k.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  change k.val<2^System.Platform.numBits
  rcases System.Platform.numBits_eq with bits|bits <;> rw [bits] <;> omega

/-- The extracted StepBy loop and its height loop emit the modeled groups,
including the exact active count and all upper heights in the final group. -/
theorem groups_spec (a k cut : U32) (width : Usize) (init : alloc.vec.Vec (U64 × Job))
    (height : a.val≤14) (trees : k.val≤35) (split : cut.val≤a.val)
    (positive : 0<width.val)
    (room : init.length+k.val*(1+(a.val-cut.val))≤Usize.max) :
    groups ⟨⟨0#usize,UScalar.cast .Usize k⟩,width⟩ a k width init cut ⦃ jobs =>
      jobs.val.map view=init.val.map view ++
        (groupedJobs width.val positive 0 k.val cut.val a.val).map Sum.inr ⦄ := by
  let capacity := 1+(a.val-cut.val)
  let finish := UScalar.cast .Usize k
  let suffix : Nat → List (Sum plan.Entry GroupJob) := fun first =>
    (groupedJobs width.val positive first (k.val-first) cut.val a.val).map Sum.inr
  have endVal : finish.val=k.val := tree_count_cast k trees
  unfold groups
  apply loop.spec_decr_nat
    (measure := fun q : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize) ×
      alloc.vec.Vec (U64 × Job) => k.val-q.1.iter.start.val)
    (inv := fun q => q.1.iter.end=finish ∧ q.1.step_by=width ∧ q.1.iter.start.val≤k.val ∧
      q.2.length+(k.val-q.1.iter.start.val)*capacity≤Usize.max ∧
      q.2.val.map view ++ suffix q.1.iter.start.val=init.val.map view ++ suffix 0)
  · rintro ⟨it,cur⟩ ⟨last,stepSize,upper,budget,prior⟩
    simp only at last stepSize upper budget prior ⊢
    unfold groups.body
    step with core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it
      (by rwa [stepSize]) as ⟨tag,next,advanced,ends,sameWidth⟩
    by_cases more : it.iter.start.val<k.val
    · have live : it.iter.start.val < it.iter.end.val := by rwa [last,endVal]
      simp only [live,ite_true] at advanced
      obtain ⟨found,advanced⟩ := advanced
      simp only [found,lift,bind_ok]
      step as ⟨left,leftEq⟩
      let first := it.iter.start.val
      let active := core.cmp.impls.OrdUsize.min left width
      have remaining : left.val=k.val-first := by simpa [finish,endVal,first] using leftEq
      have lanes : active.val=min (k.val-first) width.val := by
        simp only [active,core.cmp.impls.OrdUsize.min]
        split <;> scalar_tac
      have advance : next.iter.start.val=first+active.val := by
        rw [advanced,last,endVal,stepSize,lanes]
        change min (first+width.val) k.val=_
        calc
          min (first+width.val) k.val = min (first+width.val) (first+(k.val-first)) :=
            congrArg (min (first+width.val)) (Nat.add_sub_of_le upper).symm
          _ = _ := by rw [Nat.add_min_add_left,Nat.min_comm width.val]
      have liveLanes : 0<active.val := by rw [lanes];exact Nat.lt_min.mpr ⟨by omega,positive⟩
      have within : first+active.val≤k.val := by rw [lanes];have h := Nat.min_le_left (k.val-first) width.val;omega
      have enough : cur.length+capacity≤Usize.max := by
        have h := Nat.mul_le_mul_right capacity (show 1≤k.val-first by omega)
        rw [Nat.one_mul] at h
        change cur.length+(k.val-first)*capacity≤Usize.max at budget
        omega
      step as ⟨power,shifted,_⟩
      have bound := Nat.pow_le_pow_right (by decide : 0<2) (split.trans height)
      have value : power.val=2^cut.val := by
        rw [shifted,Nat.one_shiftLeft,Nat.mod_eq_of_lt]
        rw [U64.size_eq]
        omega
      step as ⟨weight,_⟩
      have canPush : cur.val.length<Usize.max :=
        (show cur.length<cur.length+capacity by dsimp [capacity];omega).trans_le enough
      step with alloc.vec.Vec.push_spec cur (weight,Job.ForsGroupSmall it.iter.start active cut)
        canPush as ⟨low,pushed⟩
      have lowSize : low.length=cur.length+1 := by
        change low.val.length=cur.val.length+1
        simp [pushed]
      have highRoom : low.length+(a.val-cut.val)≤Usize.max := by
        calc
          low.length+(a.val-cut.val) = cur.length+capacity := by simp [lowSize,capacity,Nat.add_assoc]
          _ ≤ Usize.max := enough
      step with highs_spec it.iter.start active a cut low height split highRoom as ⟨out,size,entries⟩
      refine ⟨ends.trans last,sameWidth.trans stepSize,by omega,?_,?_,by omega⟩
      · have h := Nat.mul_le_mul_right capacity (show 1+(k.val-next.iter.start.val)≤k.val-first by omega)
        rw [Nat.add_mul,Nat.one_mul] at h
        rw [size,lowSize]
        change cur.length+(k.val-first)*capacity≤Usize.max at budget
        have used : cur.length+1+(a.val-cut.val)=cur.length+capacity := by
          simp [capacity,Nat.add_assoc]
        rw [used]
        omega
      · have unfoldSuffix : suffix first=
            (groupJobs first active.val cut.val a.val).map Sum.inr ++ suffix next.iter.start.val := by
          unfold suffix
          rw [groupedJobs]
          have nonempty : 0<k.val-first := by omega
          simp only [nonempty,↓reduceDIte,List.map_append,←lanes,advance,Nat.sub_add_eq]
        calc
          _ = cur.val.map view ++ ((groupJobs first active.val cut.val a.val).map Sum.inr ++ suffix next.iter.start.val) := by
            simp [entries,pushed,groupJobs,view,List.map_map,Function.comp_def,List.append_assoc,first,active]
          _ = _ := unfoldSuffix ▸ prior
    · have lastPos : it.iter.start.val=k.val := by omega
      have done : ¬(it.iter.start.val < it.iter.end.val) := by rwa [last,endVal]
      simp only [done,ite_false] at advanced
      simp only [advanced.1,step_simps]
      have empty : suffix it.iter.start.val=[] := by
        unfold suffix
        rw [lastPos,Nat.sub_self,groupedJobs]
        simp
      rw [empty,List.append_nil] at prior
      simpa only [suffix,Nat.sub_zero] using prior
  · exact ⟨rfl,rfl,Nat.zero_le _,by simpa [capacity] using room,rfl⟩

def build (p : params.Params) (active cap width : Usize) (cut : U32) := do
  let init := alloc.vec.Vec.with_capacity (U64 × Job) cap
  let xs ← plan.layers Job.Xmss ⟨0#usize,active⟩ p.hp init
  groups ⟨⟨0#usize,UScalar.cast .Usize p.k⟩,width⟩ p.a p.k width xs cut

/-- The extracted SHAKE planner supplies every destination exactly once.
The unstable sort may choose any permutation, including within equal weights. -/
theorem sorted_ownership {N : Usize} (p : params.Params) (pn : slhdsa.PN (toSlhParams p) N)
    (active cap width : Usize) (cut : U32) (depth : active.val≤p.d.val)
    (positive : 0<width.val) (split : cut.val≤p.a.val) :
    build p active cap width cut ⦃ jobs =>
      jobs.val.map view = (plan.rows p.hp.val active.val).map Sum.inl ++
        (groupedJobs width.val positive 0 p.k.val cut.val p.a.val).map Sum.inr ∧
      ∀ sorted : List (U64 × Job), sorted.Perm jobs.val → ∀ simd : Bool,
        (sorted.flatMap (queueSlots simd (active.val*p.hp.val) p.a.val ∘ view)).Perm
          (List.range (active.val*p.hp.val+p.k.val*(p.a.val+1))) ⦄ := by
  let project : U64 × Job → plan.Entry := fun row => (view row).elim id (fun _ => (0,0,0,0))
  have d : p.d.val≤22 := pn.valid.d_le
  have hp : p.hp.val≤9 := pn.valid.hp_le
  have a : p.a.val≤14 := pn.valid.a_le
  have k : p.k.val≤35 := pn.valid.k_le
  have xmssLimit := Nat.mul_le_mul (depth.trans d) hp
  have forsLimit := Nat.mul_le_mul k (show 1+(p.a.val-cut.val)≤15 by omega)
  have large := slhdsa.cache.endtoend.usize_max_ge
  unfold build
  step with plan.layers_spec Job.Xmss project (fun _ _ _ _ => rfl) p.hp active
    (alloc.vec.Vec.with_capacity (U64 × Job) cap) hp
    (by simp [alloc.vec.Vec.with_capacity];omega) as ⟨xs,length,entries⟩
  have len : xs.length=active.val*p.hp.val := by simpa [alloc.vec.Vec.with_capacity] using length
  have planned : xs.val.map project=plan.rows p.hp.val active.val := by
    simpa [alloc.vec.Vec.with_capacity] using entries
  have shared : xs.val.map view=(plan.rows p.hp.val active.val).map Sum.inl := by
    rw [←planned,List.map_map]
    apply List.map_congr_left
    rintro ⟨weight,job⟩ mem
    have image := List.mem_map_of_mem (f:=project) mem
    rw [planned] at image
    have impossible : (0,0,0,0) ∉ plan.rows p.hp.val active.val := by
      intro h
      have value := (plan.row_member.mp h).2.2.2
      norm_num at value
    cases job <;> first | rfl | exact (impossible image).elim
  step with groups_spec p.a p.k cut width xs a k split positive (by rw [len];omega) as ⟨jobs,grouped⟩
  rw [shared] at grouped
  refine ⟨grouped,?_⟩
  intro sorted perm simd
  have order := perm.map view
  rw [grouped] at order
  simpa only [List.flatMap_map,Function.comp_def] using
    queue_ownership simd p.hp.val active.val p.a.val p.k.val cut.val width.val positive split _ order

def TicketBounds (p : params.Params) (active width : Usize) (cut : U32) : Job → Prop
  | .Xmss j h dest => j.val<active.val ∧ h.val<p.hp.val ∧ dest.val=j.val*p.hp.val+h.val
  | .ForsGroupSmall start live stop =>
    0<live.val ∧ live.val≤width.val ∧ start.val+live.val≤p.k.val ∧ stop.val=cut.val
  | .ForsGroupLevel start live h =>
    0<live.val ∧ live.val≤width.val ∧ start.val+live.val≤p.k.val ∧ h.val<p.a.val

theorem sorted_ticket (p : params.Params) (active width : Usize) (cut : U32)
    (positive : 0<width.val) {jobs sorted : List (U64 × Job)}
    (entries : jobs.map view = (plan.rows p.hp.val active.val).map Sum.inl ++
      (groupedJobs width.val positive 0 p.k.val cut.val p.a.val).map Sum.inr)
    (perm : sorted.Perm jobs) (w : U64) (job : Job) (mem : (w,job)∈sorted) :
    TicketBounds p active width cut job := by
  have found := List.mem_map_of_mem (f:=view) (perm.mem_iff.mp mem)
  rw [entries] at found
  cases job with
  | Xmss layer h slot =>
    have row : (w.val,layer.val,h.val,slot.val)∈plan.rows p.hp.val active.val := by
      simpa [view] using found
    obtain ⟨j,z,d,_⟩ := plan.row_member.mp row
    exact ⟨j,z,d⟩
  | ForsGroupSmall start live stop =>
    have row : GroupJob.small start.val live.val stop.val∈groupedJobs width.val positive 0 p.k.val cut.val p.a.val := by
      simpa [view] using found
    obtain ⟨_,pos,bound,size,h⟩ := grouped_bounds width.val positive 0 p.k.val cut.val p.a.val row
    exact ⟨pos,bound,by simpa using size,h⟩
  | ForsGroupLevel start live h =>
    have row : GroupJob.level start.val live.val h.val∈groupedJobs width.val positive 0 p.k.val cut.val p.a.val := by
      simpa [view] using found
    obtain ⟨_,pos,bound,size,_,height⟩ := grouped_bounds width.val positive 0 p.k.val cut.val p.a.val row
    exact ⟨pos,bound,by simpa using size,height⟩

end CacheopsRust.cache.parallelSign.shakePlan
