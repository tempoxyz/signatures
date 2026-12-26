import Parallel.CacheShakeValues
import Parallel.CachePhysicalReads
import Parallel.ForsPacket

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign.shakePlan
open slhdsa ShakeBatch ParallelCachedRead
set_option linter.concreteInstances false

private abbrev Writes (N : Usize) := List (Nat × Array U8 N)

def forsRows {N : Usize} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (a : address.Adrs) :=
  ParallelCached.forsRows (Shake.params (toSlhParams p)) (bytes md.val) (bytes sk.val)
    (bytes seed.val) (adrsS (toSlhAdrs a))

private def columnSlots (base height first active col : Nat) : List Nat :=
  (List.range active).map fun lane => base+(first+lane)*(height+1)+col

private def columnWrites {N w : Usize} (base height first active col : Nat) (values : Array (Array U8 N) w) :
    Writes N :=
  (List.range active).map fun lane => (base+(first+lane)*(height+1)+col,values.val[lane]!)

private theorem remove_base (base row col : Nat) : base+row+col-base=row+col := by omega

private theorem column_values {N w : Usize} (source : List Spec.Bytes) (base height first active col : Nat)
    (values : Array (Array U8 N) w)
    (correct : ∀ lane<active, bytes values.val[lane]!.val=source[(first+lane)*(height+1)+col]!) :
    (columnWrites base height first active col values).map byteEntry =
      (columnSlots base height first active col).map (fun slot => (slot,source[slot-base]!)) := by
  simp only [columnWrites,columnSlots,List.map_map]
  apply List.map_congr_left
  intro lane live
  have index : base+(first+lane)*(height+1)+col-base=(first+lane)*(height+1)+col := by omega
  simp only [Function.comp_apply,byteEntry,index,Prod.mk.injEq,true_and]
  exact correct lane (List.mem_range.mp live)

private def collect {T V : Type} (f : T → Result V) : List T → Result (List V)
  | [] => ok []
  | x::xs => do
    let head ← f x
    let tail ← collect f xs
    ok (head::tail)

private theorem collect_spec {T V W : Type} (f : T → Result V) (view : V → W)
    (expect : T → W) (xs : List T)
    (correct : ∀ x∈xs, f x ⦃ out => view out=expect x ⦄) :
    collect f xs ⦃ out => out.map view=xs.map expect ⦄ := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    unfold collect
    step with correct x (by simp) as ⟨head,first⟩
    step with ih (by intro i live;exact correct i (List.mem_cons_of_mem _ live)) as ⟨tail,rest⟩
    simp [first,rest]

section Packed
variable [machine : Machine]

def packedLevel {N : Usize} (p : params.Params) (digits : Slice U32) (base : Nat) (first active : Usize)
    (height : U32) (sk seed : Array U8 N) (a : address.Adrs) : Result (Writes N) := do
  let vals ← groupLevel p digits first active height sk seed a
  ok (columnWrites base p.a.val first.val active.val (1+height.val) vals)

def packedSmall {N : Usize} (p : params.Params) (digits : Slice U32) (base : Nat) (first active : Usize)
    (cut : U32) (sk seed : Array U8 N) (a : address.Adrs) : Result (Writes N) := do
  let secs ← groupSecrets p digits first active sk seed a
  let auth ← collect (fun h => packedLevel p digits base first active (RawFors.word .U32 h) sk seed a)
    (List.range cut.val)
  ok (columnWrites base p.a.val first.val active.val 0 secs ++ auth.flatten)

theorem packed_level_writes {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk seed : Array U8 N) (a : address.Adrs) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decode : ∀ t<p.k.val, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!)
    (base : Nat) (first active : Usize) (positive : 0<active.val) (width : active.val≤machine.width.val)
    (size : first.val+active.val≤p.k.val) (height : U32) (below : height.val<p.a.val)
    (permutes : PermutationCorrect) :
    packedLevel p digits base first active height sk seed a ⦃ writes =>
      writes.map byteEntry = (destinations true base p.a.val (.level first.val active.val height.val)).map
        (fun slot => (slot,(forsRows p md sk seed a)[slot-base]!)) ⦄ := by
  unfold packedLevel
  step with group_level_values p pn sk seed a md digits count decode first active positive width size
    height below permutes as ⟨vals,values⟩
  simpa [Nat.add_comm 1 height.val,destinations,columnSlots,forsSlot] using
    column_values (forsRows p md sk seed a) base p.a.val first.val active.val (height.val+1) vals values

theorem packed_small_writes {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk seed : Array U8 N) (a : address.Adrs) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decode : ∀ t<p.k.val, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!)
    (base : Nat) (first active : Usize) (positive : 0<active.val) (width : active.val≤machine.width.val)
    (size : first.val+active.val≤p.k.val) (cut : U32) (below : cut.val≤p.a.val)
    (permutes : PermutationCorrect) :
    packedSmall p digits base first active cut sk seed a ⦃ writes =>
      writes.map byteEntry = (destinations true base p.a.val (.small first.val active.val cut.val)).map
        (fun slot => (slot,(forsRows p md sk seed a)[slot-base]!)) ⦄ := by
  let source := forsRows p md sk seed a
  let pair := fun slot => (slot,source[slot-base]!)
  let column := columnSlots base p.a.val first.val active.val
  have cutBound : cut.val≤14 := below.trans pn.valid.a_le
  unfold packedSmall
  step with group_secrets_values p pn sk seed a md digits count decode first active positive width size permutes
    as ⟨secs,values⟩
  have levels : collect (fun h => packedLevel p digits base first active (RawFors.word .U32 h) sk seed a)
      (List.range cut.val) ⦃ auth => auth.map (List.map byteEntry) =
        (List.range cut.val).map (fun h => (column (h+1)).map pair) ⦄ := by
    apply collect_spec
    intro h live
    have small := List.mem_range.mp live
    have word : (RawFors.word .U32 h).val=h :=
      RawFors.word_eq h (by change h<2^32;omega)
    have checked := packed_level_writes p pn sk seed a md digits count decode base first active positive width size
      (RawFors.word .U32 h) (by rw [word];omega) permutes
    simpa [word,column,columnSlots,destinations,forsSlot,pair,source] using checked
  step with levels as ⟨auth,authEq⟩
  have secret := column_values source base p.a.val first.val active.val 0 secs (by simpa [source,forsRows] using values)
  rw [List.map_append,secret,List.map_flatten,authEq]
  change (column 0).map pair ++ ((List.range cut.val).map (fun h => (column (h+1)).map pair)).flatten =
    (destinations true base p.a.val (.small first.val active.val cut.val)).map pair
  simp [destinations,List.product,List.map_flatMap,List.flatMap_map,List.map_map,List.flatMap_def,
    List.range_succ_eq_map,column,columnSlots,Function.comp_def,forsSlot]

end Packed

private theorem tree_word (tree : Nat) (bound : tree<35) :
    (RawFors.word .Usize tree).val=tree := by
  apply RawFors.word_eq
  change tree<2^System.Platform.numBits
  rcases System.Platform.numBits_eq with bits|bits <;> rw [bits] <;> omega

def scalarLevelWrites {N : Usize} (p : params.Params) (digits : Slice U32)
    (base : Nat) (first active : Usize) (height : U32) (sk seed : Array U8 N) (a : address.Adrs) :
    Result (Writes N) :=
  collect (fun lane => do
    let tree := first.val+lane
    let value ← scalarLevel p digits (RawFors.word .Usize tree) height sk seed a
    ok (base+tree*(p.a.val+1)+1+height.val,value)) (List.range active.val)

def scalarSmallWrites {N : Usize} (p : params.Params) (digits : Slice U32)
    (base : Nat) (first active : Usize) (cut : U32) (sk seed : Array U8 N) (a : address.Adrs) :
    Result (Writes N) := do
  let grouped ← collect (fun lane => do
    let tree := first.val+lane
    let t := RawFors.word .Usize tree
    let start := base+tree*(p.a.val+1)
    let secret ← scalarSecret p digits t sk seed a
    let auth ← collect (fun h => do
      let value ← scalarLevel p digits t (RawFors.word .U32 h) sk seed a
      ok (start+1+h,value)) (List.range cut.val)
    ok ((start,secret)::auth)) (List.range active.val)
  ok grouped.flatten

theorem scalar_level_writes {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk seed : Array U8 N) (a : address.Adrs) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decode : ∀ t<p.k.val, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!)
    (base : Nat) (first active : Usize) (size : first.val+active.val≤p.k.val)
    (height : U32) (below : height.val<p.a.val) :
    scalarLevelWrites p digits base first active height sk seed a ⦃ writes =>
      writes.map byteEntry = (destinations false base p.a.val (.level first.val active.val height.val)).map
        (fun slot => (slot,(forsRows p md sk seed a)[slot-base]!)) ⦄ := by
  have trees : p.k.val≤35 := pn.valid.k_le
  unfold scalarLevelWrites
  simp only [destinations,List.map_map,forsSlot]
  apply collect_spec
  intro lane mem
  have inside := List.mem_range.mp mem
  have tree : first.val+lane<p.k.val := by omega
  have tv := tree_word (first.val+lane) (by omega)
  step with scalar_level_value p pn sk seed a md digits count _ (by rwa [tv])
    (decode _ (by rwa [tv])) height below as ⟨out,value⟩
  have offset : base+(first.val+lane)*(p.a.val+1)+(height.val+1)-base=
    (first.val+lane)*(p.a.val+1)+(height.val+1) := by omega
  have dest : base+(first.val+lane)*(p.a.val+1)+1+height.val=
    base+(first.val+lane)*(p.a.val+1)+(height.val+1) := by omega
  rw [tv] at value
  change (base+(first.val+lane)*(p.a.val+1)+1+height.val,bytes out.val) =
    (base+(first.val+lane)*(p.a.val+1)+(height.val+1),
      (forsRows p md sk seed a)[base+(first.val+lane)*(p.a.val+1)+(height.val+1)-base]!)
  rw [offset,dest]
  exact congrArg (Prod.mk _) value

theorem scalar_small_writes {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk seed : Array U8 N) (a : address.Adrs) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decode : ∀ t<p.k.val, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!)
    (base : Nat) (first active : Usize) (size : first.val+active.val≤p.k.val)
    (cut : U32) (below : cut.val≤p.a.val) :
    scalarSmallWrites p digits base first active cut sk seed a ⦃ writes =>
      writes.map byteEntry = (destinations false base p.a.val (.small first.val active.val cut.val)).map
        (fun slot => (slot,(forsRows p md sk seed a)[slot-base]!)) ⦄ := by
  let source := forsRows p md sk seed a
  let row := fun lane col => (base+(first.val+lane)*(p.a.val+1)+col,source[(first.val+lane)*(p.a.val+1)+col]!)
  let authStep := fun lane h => do
    let tree := first.val+lane
    let value ← scalarLevel p digits (RawFors.word .Usize tree) (RawFors.word .U32 h) sk seed a
    ok (base+tree*(p.a.val+1)+1+h,value)
  let writeRow := fun lane => do
    let tree := first.val+lane
    let secret ← scalarSecret p digits (RawFors.word .Usize tree) sk seed a
    let auth ← collect (authStep lane) (List.range cut.val)
    ok ((base+tree*(p.a.val+1),secret)::auth)
  have trees : p.k.val≤35 := pn.valid.k_le
  have heights : p.a.val≤14 := pn.valid.a_le
  have each : ∀ lane∈List.range active.val, writeRow lane ⦃ out =>
      out.map byteEntry=(List.range (cut.val+1)).map (row lane) ⦄ := by
    intro lane mem
    have inside := List.mem_range.mp mem
    let tree := first.val+lane
    let t := RawFors.word .Usize tree
    have live : tree<p.k.val := by dsimp [tree];omega
    have tv : t.val=tree := tree_word tree (by omega)
    have chosen := decode t.val (by rwa [tv])
    unfold writeRow
    step with scalar_secret_value p pn sk seed a md digits count t (by rwa [tv]) chosen as ⟨secret,secretValue⟩
    have eachAuth : ∀ h∈List.range cut.val, authStep lane h ⦃ out =>
        byteEntry out=row lane (h+1) ⦄ := by
      intro h inRange
      have small := List.mem_range.mp inRange
      let z := RawFors.word .U32 h
      have zv : z.val=h := RawFors.word_eq h (by change h<2^32;omega)
      unfold authStep
      step with scalar_level_value p pn sk seed a md digits count t (by rwa [tv]) chosen z (by rw [zv];omega)
        as ⟨out,value⟩
      rw [tv,zv] at value
      simp [byteEntry,row,value,tree,source,forsRows,Nat.add_assoc,Nat.add_comm 1]
    step with collect_spec _ byteEntry _ _ eachAuth as ⟨auth,authValue⟩
    rw [tv] at secretValue
    simp [List.range_succ_eq_map,row,List.map_map,Function.comp_def,byteEntry,authValue,secretValue,tree,source,forsRows]
  change (do let grouped ← collect writeRow (List.range active.val); ok grouped.flatten) ⦃ _ ⦄
  step with collect_spec _ (List.map byteEntry) _ _ each as ⟨grouped,written⟩
  rw [List.map_flatten,written]
  simp [destinations,List.product,List.map_map,List.flatMap_def,Function.comp_def,forsSlot,remove_base]

section Ticket
variable [machine : Machine]

def widthFor (simd : Bool) : Usize := if simd then machine.width else 1#usize

/-- Physical write journal for each cached SHAKE job, including the
different execution order of the scalar and packed small branches. -/
def ticket {N : Usize} (simd : Bool) (p : params.Params) (digits : Slice U32) (base : Nat)
    (layers : Layers) (sk seed : Array U8 N) (a : address.Adrs) : Job → Result (Writes N)
  | .Xmss j h dest => do
    let (slot,value) ← xmssTicket (.shake seed) layers j h dest sk
    ok [(slot.val,value)]
  | .ForsGroupLevel first active height =>
    if simd then packedLevel p digits base first active height sk seed a
    else scalarLevelWrites p digits base first active height sk seed a
  | .ForsGroupSmall first active cut =>
    if simd then packedSmall p digits base first active cut sk seed a
    else scalarSmallWrites p digits base first active cut sk seed a

private theorem fors_after_xmss (simd : Bool) (base height : Nat) (job : GroupJob)
    (dest : Nat) (mem : dest∈destinations simd base height job) : base≤dest := by
  cases job <;> cases simd <;> simp only [destinations,if_true,if_false,Bool.false_eq_true] at mem <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem <;> simp [forsSlot] <;> omega

theorem ticket_writes {N : Usize} (simd : Bool) (permutes : simd=true → PermutationCorrect)
    (p : params.Params) (pn : PN (toSlhParams p) N) (md : Slice U8) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decode : ∀ t<p.k.val, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!)
    (sk seed : Array U8 N) (a : address.Adrs) (tree : U64) (leaf : U32) (leafBound : leaf.val<2^p.hp.val)
    (layers : Layers) (table : LayerTable p.hp.val tree.val leaf.val p.d.val layers)
    (active : Usize) (cut : U32) (depth : active.val≤p.d.val) (split : cut.val≤p.a.val)
    (hit : Option (List Spec.Bytes)) (levels : ParallelCached.activeLayers (Shake.params (toSlhParams p)) hit=active.val)
    (w : U64) (job : Job) (eligible : TicketBounds p active (widthFor simd) cut job) :
    let base := active.val*p.hp.val
    let value := ParallelCached.desired (Shake.params (toSlhParams p)) (bytes md.val) (bytes sk.val)
      (bytes seed.val) (adrsS (toSlhAdrs a)) tree.val leaf.val hit
    ticket simd p digits base layers sk seed a job ⦃ writes =>
      writes.map byteEntry=(queueSlots simd base p.a.val (view (w,job))).map (fun i => (i,value i)) ⦄ := by
  intro base value
  have offset : ParallelCached.activeLayers (Shake.params (toSlhParams p)) hit *
      (Shake.params (toSlhParams p)).hp=base := by rw [levels];rfl
  have ford (j : GroupJob) :
      (destinations simd base p.a.val j).map (fun i => (i,(forsRows p md sk seed a)[i-base]!)) =
        (destinations simd base p.a.val j).map (fun i => (i,value i)) := by
    apply List.map_congr_left
    intro dest mem
    have outside := Nat.not_lt.mpr (fors_after_xmss simd base p.a.val j dest mem)
    simp [value,ParallelCached.desired,offset,outside,forsRows]
  cases job with
  | Xmss j h dest =>
    obtain ⟨live,below,place⟩ := eligible
    have before : dest.val<base := calc
      _ = j.val*p.hp.val+h.val := place
      _ < (j.val+1)*p.hp.val := by rw [Nat.add_mul,Nat.one_mul];omega
      _ ≤ _ := Nat.mul_le_mul_right _ live
    unfold ticket
    step with xmss_table_ticket_fips (.shake seed) trivial p pn sk tree leaf leafBound j (live.trans_le depth)
      h below dest place layers table as ⟨slot,v,eq,correct⟩
    subst slot
    simpa [queueSlots,view,byteEntry,value,ParallelCached.desired,offset,before,ForestSeed.param,ForestSeed.public] using correct
  | ForsGroupLevel first live height =>
    obtain ⟨pos,within,size,below⟩ := eligible
    have correct := ford (.level first.val live.val height.val)
    cases simd
    · apply WP.spec_mono (scalar_level_writes p pn sk seed a md digits count decode base first live size height below)
      exact fun _ writes => writes.trans correct
    · apply WP.spec_mono (packed_level_writes p pn sk seed a md digits count decode base first live pos
        (by simpa [widthFor] using within) size height below (permutes rfl))
      exact fun _ writes => writes.trans correct
  | ForsGroupSmall first live stop =>
    obtain ⟨pos,within,size,endAt⟩ := eligible
    have below : stop.val≤p.a.val := endAt ▸ split
    have correct := ford (.small first.val live.val stop.val)
    cases simd
    · apply WP.spec_mono (scalar_small_writes p pn sk seed a md digits count decode base first live size stop below)
      exact fun _ writes => writes.trans correct
    · apply WP.spec_mono (packed_small_writes p pn sk seed a md digits count decode base first live pos
        (by simpa [widthFor] using within) size stop below (permutes rfl))
      exact fun _ writes => writes.trans correct

end Ticket
end CacheopsRust.cache.parallelSign.shakePlan
