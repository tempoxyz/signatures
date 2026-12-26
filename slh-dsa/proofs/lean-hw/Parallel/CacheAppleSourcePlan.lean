import Parallel.CacheAppleCompletedLayers
import Parallel.CacheAppleWideWots
import Parallel.CacheArmResetLayout
import Parallel.CacheArmJoinedBytes

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign
open slhdsa ParallelCached ParallelCachedRead ParallelCached.Tickets

/-- The source planner supplies the same byte-valued jobs later named in
    the physical return. Capacity includes all final failed ticket claims. -/
def SourcePlan (jobs : TypedPlan N) (total : Nat) (value : Nat → Spec.Bytes) : Prop :=
  BoundedQueue jobs ∧ ∃ plan : List (List Nat),
    plan.flatten.Perm (List.range total) ∧
      jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,value i))

open ParallelCached.ArmCoherence in
/-- A physical owner fetch for every required cell. The source plan fixes
    both its decoded slot and the expected digest in the same typed row. -/
theorem SourcePlan.packed_owner {jobs : TypedPlan N} (prepared : SourcePlan jobs total value)
    {returned : Fin count → Nat} (tickets : TicketIndices returned jobs.length workers)
    (sorted heap : JobCollect.Memory α) (base : BitVec 64) (fits : base.toNat + 24*jobs.length ≤ 2^64)
    (allocation : ∀ offset < 24*jobs.length, heap (base.toNat+offset) = JobCollect.collect 24 sorted 0 jobs.length offset)
    (decode : (Fin 24 → α) → List Nat)
    (source : ∀ i : Fin jobs.length, decode (fun b => sorted (i.val*32+8+b.val)) = jobs[i.val].map Prod.fst)
    (stop : Fin count) (exhausted : jobs.length ≤ returned stop) (inside : slot < total) :
    ∃! i, ∃ h : returned i < jobs.length, slot ∈ packedTargets returned heap base decode i ∧
      (slot,value slot) ∈ jobs[returned i].map byteEntry := by
  obtain ⟨_,plan,cover,packed⟩ := prepared
  have projected := congrArg (List.map (List.map Prod.fst)) packed
  have rows : jobs.map (List.map Prod.fst) = plan := by
    simpa [List.map_map,Function.comp_def,byteEntry] using projected
  subst plan
  let targets := jobs.map (List.map Prod.fst)
  have len : targets.length = jobs.length := by simp [targets]
  have physical (i : Fin targets.length) :
      decode (fun b => sorted (i.val*32+8+b.val)) = targets[i.val] := by
    simpa [targets] using source ⟨i.val,len ▸ i.isLt⟩
  have numbered : TicketIndices returned targets.length workers := len ▸ tickets
  obtain ⟨i,⟨used,owns⟩,uniqueOwner⟩ := numbered.packed_cell_owner (cover.nodup_iff.mpr List.nodup_range)
    sorted heap base (len ▸ fits) (len ▸ allocation) decode physical stop (len ▸ exhausted)
    (cover.mem_iff.mpr (List.mem_range.mpr inside))
  have read := numbered.packed_targets sorted heap base (len ▸ fits) (len ▸ allocation) decode physical i used
  rw [List.getElem?_eq_getElem used] at read
  have valid : returned i < jobs.length := len ▸ used
  have entry := congrArg (fun xs => xs[returned i]?) packed
  simp only [List.getElem?_map,List.getElem?_eq_getElem valid,Option.map_some,Option.some.injEq] at entry
  refine ⟨i,⟨valid,owns,?_⟩,?_⟩
  · rw [entry]
    rw [← Option.some.inj read] at owns
    exact List.mem_map_of_mem (f:=fun j => (j,value j)) (by simpa [targets] using owns)
  · rintro j ⟨hj,own,_⟩
    exact uniqueOwner j ⟨len ▸ hj,own⟩

/-- Any byte-valued entry of a typed row agrees with the source value of its slot. -/
theorem SourcePlan.member_value {jobs : TypedPlan N} (prepared : SourcePlan jobs total value)
    (j : Fin jobs.length) (member : (slot,v) ∈ jobs[j.val].map byteEntry) : v = value slot := by
  obtain ⟨_,plan,_,packed⟩ := prepared
  have row := List.mem_map_of_mem (f:=List.map byteEntry) (List.getElem_mem j.isLt)
  rw [packed] at row
  obtain ⟨xs,_,eq⟩ := List.mem_map.mp row
  rw [← eq] at member
  obtain ⟨x,_,h⟩ := List.mem_map.mp member
  cases h
  rfl

open ParallelCached.ArmCoherence ParallelCached.ArmReadback ParallelCached.CopyProgram in
/-- A post-join physical byte load has the source-planned value when each
    classified producer implements its own typed row. The modification
    inventory can assign stores to any fetch. Packed ownership identifies
    the fetch, and Arm readback selects its actual callback store. -/
theorem SourcePlan.read_packed_lane {jobs : TypedPlan N} (prepared : SourcePlan jobs total value)
    {returned : Fin count → Nat} (tickets : TicketIndices returned jobs.length workers)
    (sorted heap : JobCollect.Memory α) (base : BitVec 64) (fits : base.toNat + 24*jobs.length ≤ 2^64)
    (allocation : ∀ offset < 24*jobs.length, heap (base.toNat+offset) = JobCollect.collect 24 sorted 0 jobs.length offset)
    (decode : (Fin 24 → α) → List Nat)
    (source : ∀ i : Fin jobs.length, decode (fun b => sorted (i.val*32+8+b.val)) = jobs[i.val].map Prod.fst)
    (stop : Fin count) (exhausted : jobs.length ≤ returned stop) (inside : slot < total)
    (input : Fin count → Fin N.val → Spec.Byte)
    (produced : ∀ i (hi : returned i < jobs.length), slot ∈ packedTargets returned heap base decode i →
      (slot,List.ofFn (input i)) ∈ jobs[returned i].map byteEntry)
    (ops : List (Transfer N.val)) (sites : List (StoreSite × Nat))
    (accepted : accepts ops = true) (linked : armSites ops sites = true)
    (regs : Fin count → Registers Spec.Byte) (writes : Fin count → Writes N.val Spec.Byte)
    (executed : ∀ i, returned i < jobs.length → slot ∈ packedTargets returned heap base decode i →
      transfers (input i) ops (regs i) = some (writes i))
    {rc : RC11.Events E} (p : Projection rc) (guard : RC11.Guard rc.candidate participants)
    (binding : GuardEvents p guard) {loc : RC11.Location rc.candidate} (read : RC11.Read rc.candidate loc)
    (lane : Fin N.val) (tick : Fin count → StoreSite → Nat) (observed : E → Spec.Byte)
    (trans : ∀ {a b c}, rc.po a b → rc.po b c → rc.po a c)
    (stores : ∀ i, returned i < jobs.length → slot ∈ packedTargets returned heap base decode i →
      ∀ site v, (site,v) ∈ laneStores (sites.map Prod.fst) (writes i) lane →
        let k := tick i site+1
        loc.modified k ∧ p.write (loc.event k) ∧ p.mem (loc.event k) ∧ p.sameLoc (loc.event k) read.event ∧
          guard.ordered (loc.event k) read.event ∧ observed (loc.event k) = v)
    (inventory : ∀ k, loc.modified (k+1) → ∃ i, returned i < jobs.length ∧
      slot ∈ packedTargets returned heap base decode i ∧
      ∃ site v, (site,v) ∈ laneStores (sites.map Prod.fst) (writes i) lane ∧ tick i site = k)
    (readValue : ∀ w, rc.rf w read.event → observed read.event = observed w)
    (rd : p.read read.event) (rm : p.mem read.event) :
    ∃ i site, slot ∈ packedTargets returned heap base decode i ∧ read.source = tick i site+1 ∧
      (value slot)[lane.val]? = some (observed read.event) := by
  obtain ⟨i,⟨hi,target,_⟩,unique⟩ := prepared.packed_owner tickets sorted heap base fits allocation decode source stop exhausted inside
  have correct f (valid : returned f < jobs.length) (chosen : slot ∈ packedTargets returned heap base decode f) :
      List.ofFn (input f) = value slot := prepared.member_value ⟨_,valid⟩ (produced f valid chosen)
  obtain ⟨site,_,stamp,byte⟩ := ArmWorkerPath.read_callback_lane p sites accepted linked lane (input i) (regs i)
    (executed i hi target) guard binding read (tick i) observed trans (stores i hi target)
    (fun k live => by
      obtain ⟨f,hf,chosen,events⟩ := inventory k live
      have entry := produced f hf chosen
      rw [correct f hf chosen] at entry
      have eq := unique f ⟨hf,chosen,entry⟩
      exact eq ▸ events) rd rm
  refine ⟨i,site,target,stamp,?_⟩
  rw [← correct i hi target,readValue _ read.readsFrom,byte]
  simp

namespace sha2Plan

theorem source_plan {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (addr : address.Adrs) (tree : U64) (leaf : U32) (leafBound : leaf.val<2^p.hp.val)
    (hit : Option (List Spec.Bytes)) (active cap stride : Usize) (cut : U32)
    (levels : activeLayers (paramsS (toSlhParams p)) hit=active.val)
    (split : cut.val≤p.a.val) (strideEq : stride.val=p.a.val+1) (digits : Slice U32)
    (count : digits.length=p.k.val)
    (decoded : ∀ t<digits.length, digits.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]!) :
    let base := active.val*p.hp.val
    let value := desired (paramsS (toSlhParams p)) (bytes md.val) (bytes sk.val) (bytes seed.pk_seed.val)
      (adrsS (toSlhAdrs addr)) tree.val leaf.val hit
    (do let layers ← build_layers p tree leaf
        let jobs ← build p active cap stride cut digits
        ok (layers,jobs)) ⦃ (layers,jobs) => ∀ sorted : List (U64 × Job), sorted.Perm jobs.val →
      traces (ticket p layers sk seed addr stride base) sorted ⦃ physical =>
        SourcePlan physical (base+p.k.val*(1+p.a.val)) value ⦄ ⦄ := by
  intro base value
  have depth : active.val≤p.d.val := levels ▸ Nat.sub_le _ _
  have bounded (i) (live : i<digits.length) : digits.val[i]!.val<2^p.a.val := by
    rw [decoded i live];exact Spec.base2b_getElem!_lt _ _ _ _ (count ▸ live)
  step with layer_table p pn.valid.hp_le tree leaf as ⟨layers,table⟩
  step with sorted_ownership p pn active cap stride cut digits depth split strideEq count bounded as ⟨jobs,entries,geometry⟩
  intro sorted perm
  let slotList := fun row => slots base p.a.val (view row)
  apply WP.spec_mono (traces_spec _ slotList value sorted (fun (w,job) live =>
    ticket_writes p pn md sk seed hs addr tree leaf leafBound layers table active.val cut.val depth split hit
      levels stride strideEq digits count decoded w job (sorted_ticket split entries perm live)))
  intro physical packed
  let plan := sorted.map slotList
  have cover : plan.flatten.Perm (List.range (base+p.k.val*(1+p.a.val))) := by
    simpa [plan,slotList,List.flatMap_def,base,Nat.add_comm 1] using geometry sorted perm
  refine ⟨checked_queue_bound physical plan value _ packed cover ?_ ?_,plan,cover,packed⟩
  · intro row mem
    obtain ⟨job,_,rfl⟩ := List.mem_map.mp mem
    dsimp only [slotList]
    cases view job <;> simp [slots]
  · simpa only [base,Nat.add_comm 1] using cached_slot_bound p pn active.val depth

end sha2Plan

namespace shakePlan
open ShakeBatch
variable [machine : Machine]
set_option linter.concreteInstances false

theorem source_plan {N : Usize} (simd : Bool) (enabled : 0<(widthFor simd).val)
    (permutes : simd=true → PermutationCorrect) (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (digestSize : md.length=(p.k.val*p.a.val+7)/8)
    (sk seed : Array U8 N) (addr : address.Adrs) (tree : U64) (leaf : U32)
    (leafBound : leaf.val<2^p.hp.val) (hit : Option (List Spec.Bytes)) (active : Usize)
    (levels : activeLayers (Shake.params (toSlhParams p)) hit=active.val) :
    let base := active.val*p.hp.val
    let cut := core.cmp.impls.OrdU32.min p.a 7#u32
    let value := desired (Shake.params (toSlhParams p)) (bytes md.val) (bytes sk.val) (bytes seed.val)
      (adrsS (toSlhAdrs addr)) tree.val leaf.val hit
    (do let layers ← build_layers p tree leaf
        let (digits,_,_,_,cap) ← sha2Plan.inputs p md active
        let jobs ← build p active cap (widthFor simd) cut
        ok (layers,digits,jobs)) ⦃ (layers,digits,jobs) => ∀ sorted : List (U64 × Job), sorted.Perm jobs.val →
      sha2Plan.traces (ticket simd p digits.deref base layers sk seed addr) sorted ⦃ physical =>
        SourcePlan physical (base+p.k.val*(1+p.a.val)) value ⦄ ⦄ := by
  intro base cut value
  have depth : active.val≤p.d.val := levels ▸ Nat.sub_le _ _
  have split : cut.val≤p.a.val := by simp [cut,core.cmp.impls.OrdU32.min];split <;> scalar_tac
  step with layer_table p pn.valid.hp_le tree leaf as ⟨layers,table⟩
  obtain ⟨⟨digits,stride,xmss,forsCount,cap⟩,ready,count,decode,_,_,_,_⟩ :=
    spec_imp_exists (sha2Plan.inputs_spec p pn md digestSize active depth)
  rw [ready]
  simp only [bind_ok]
  step with sorted_ownership p pn active cap (widthFor simd) cut depth enabled split as ⟨jobs,entries,ownership⟩
  intro sorted perm
  let slots := queueSlots simd base p.a.val ∘ view
  have decoded (t) (live : t<p.k.val) :
      digits.deref.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]! := by
    simpa [alloc.vec.Vec.deref] using decode t (count.symm ▸ live)
  have selectedCount : digits.deref.length=p.k.val := by simpa [alloc.vec.Vec.deref,Slice.length] using count
  apply WP.spec_mono (sha2Plan.traces_spec _ slots value sorted (fun (w,job) live =>
    ticket_writes simd permutes p pn md digits.deref selectedCount decoded sk seed addr tree leaf leafBound
      layers table active cut depth split hit levels w job
      (sorted_ticket p active (widthFor simd) cut enabled entries perm w job live)))
  intro physical packed
  let plan := sorted.map slots
  have cover : plan.flatten.Perm (List.range (base+p.k.val*(1+p.a.val))) := by
    simpa only [List.flatMap_def,plan,slots,base,Nat.add_comm 1] using ownership sorted perm simd
  refine ⟨checked_queue_bound physical plan value _ packed cover ?_ ?_,plan,cover,packed⟩
  · intro row mem
    obtain ⟨⟨w,job⟩,issued,rfl⟩ := List.mem_map.mp mem
    have validJob := sorted_ticket p active (widthFor simd) cut enabled entries perm w job issued
    apply List.length_pos_iff.mp
    have productSize (xs ys : List Nat) : (xs.product ys).length=xs.length*ys.length := List.length_product xs ys
    cases job <;> cases simd <;>
      simp_all [TicketBounds,slots,view,queueSlots,destinations]
  · simpa only [base,Nat.add_comm 1] using cached_slot_bound p pn active.val depth

end shakePlan
namespace AppleAllocator
open CachePoolHeap CachePoolHeap.Replay CachePoolHeap.Replay.MachineFill

theorem source_return {N : Usize} {computed : Result (TypedPlan N)} (p : Spec.Params) (valid : p.Valid)
    (message key randomness : Spec.Bytes) (hit : Option (List Spec.Bytes)) (reported : Usize)
    (positive : 0<reported.val) :
    let sk := Spec.block p key 0
    let pk := Spec.block p key 2
    let r := Spec.PRFmsg p (Spec.block p key 1) randomness message
    let digest := Spec.Hmsg p r pk (Spec.block p key 3) message
    let md := digest.take p.mdBytes
    let tree := Spec.digestTree p digest
    let leaf := Spec.digestLeaf p digest
    let a := {{Spec.Adrs.zero with tree := tree}.setTypeAndClear Spec.FORS_TREE with keypair := leaf}
    let root := Spec.forsPkFromSig p (Spec.forsSign p md sk pk a) md pk a
    let count := activeLayers p hit*p.hp
    let total := p.k*(1+p.a)
    ∀ raw : Execution computed pool limit count total,
      (computed ⦃ jobs => SourcePlan jobs (count+total) (desired p md sk pk a tree leaf hit) ⦄) →
      limit=requestedWorkers reported raw.jobs.length → raw.allocations.bits=64 → 0<N.val →
      CallerBytes p r root sk pk tree leaf hit raw.out (Spec.slhSignInternal p message key randomness) := by
  intro sk pk r digest md tree leaf a root count total raw prepared selected apple width
  obtain ⟨jobs,ran,bounds,plan,cover,packed⟩ := spec_imp_exists prepared
  have same : jobs=raw.jobs := by simpa using ran.symm.trans raw.queue
  subst jobs
  obtain ⟨run,steps⟩ := instruction_witness raw.jobs
  have live : 0<limit := by rw [selected]; exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have participants : ParallelKeygenHost.participants pool limit≤limit := by
    unfold ParallelKeygenHost.participants
    split
    · have := Nat.min_le_left (limit-1) pool.spawned
      omega
    · omega
  have fitRequest := bounded_counter raw.jobs bounds reported
  have fits : raw.jobs.length+limit<Usize.max := by omega
  have room := (Nat.add_le_add_left participants raw.jobs.length).trans_lt fits
  exact returned_signature p valid message key randomness hit raw run steps room plan cover packed apple width

/-- The message trace records the actual primitive inputs and outputs.
    In particular, the first recovery consumes the observed FORS bytes. -/
structure LayerCalls (p : Spec.Params) (input : SignInputs) (sk pk : Spec.Bytes)
    (active : Nat) (out : PhysicalReturn N)
    (signsCall : Spec.Bytes → Spec.Bytes → Spec.Bytes → Spec.Adrs → Spec.Bytes → Prop :=
      fun m key seed a result => result=Spec.wotsSign p m key seed a)
    (forsCall : Spec.Bytes → Spec.Bytes → Spec.Bytes → Spec.Adrs → Spec.Bytes → Prop :=
      fun sig md seed a result => result=Spec.forsPkFromSig p sig md seed a)
    (xmssCall : Nat → Spec.Bytes → Spec.Bytes → Spec.Bytes → Spec.Adrs → Spec.Bytes → Prop :=
      fun idx sig msg seed a result => result=Spec.xmssPkFromSig p idx sig msg seed a) where
  first : SignatureBuffer
  state : Nat → SignatureBuffer
  forest : List Spec.Bytes
  root : Nat → Spec.Bytes
  wots : Nat → Spec.Bytes
  rows : Nat → List Spec.Bytes
  empty : first.header.length=0
  ready : first.valid
  readForest : nativeFors out (p.k*(1+p.a))=some forest
  initialAppend : Appends first (input.randomizer :: forest) (state 0)
  initialRoot : forsCall forest.flatten input.md pk input.address (root 0)
  reads : ∀ j<p.d, observedAuth p sk pk input.tree input.leaf active j out (rows j)
  signs : ∀ j<p.d, let pos := ParallelSigning.loc p.hp input.tree input.leaf j
    signsCall (root j) sk pk
      {(ParallelSigning.addr j pos.1).setTypeAndClear Spec.WOTS_HASH with keypair := pos.2} (wots j)
  append : ∀ j<p.d, Appends (state j) (wots j :: rows j) (state (j+1))
  nextRoot : ∀ j, j+1<p.d → RootHandoff p sk pk input.tree input.leaf active j
    ((state (j+1)).suffix (state j).header.length) (root j) (root (j+1)) xmssCall

/-- The chained return theorem accepts this conversion of native ordered
    endpoint stores into the observed WOTS output at each layer. -/
def LayerCalls.of_scatter (hv : p.Valid)
    (calls : LayerCalls p input sk pk active out (ScatteredWots p)) :
    LayerCalls p input sk pk active out :=
  { calls with signs := fun j bound => (calls.signs j bound).correct hv }

/-- The caller can supply per-hash observations for both recovery operations.
    A cache hit retains its actual last-node read. -/
def LayerCalls.of_recovery {signs : Spec.Bytes → Spec.Bytes → Spec.Bytes → Spec.Adrs → Spec.Bytes → Prop}
    (calls : LayerCalls p input sk pk active out signs
    (ForsRecovery p) (XmssRecovery p)) : LayerCalls p input sk pk active out signs :=
  { calls with
    initialRoot := calls.initialRoot.correct
    nextRoot := by
      intro j hj
      have step := calls.nextRoot j hj
      unfold RootHandoff at step ⊢
      by_cases live : j<active
      · simpa [live] using (show XmssRecovery p _ _ _ _ _ _ from by simpa [live] using step).correct
      · simpa [live] using step }

/-- Specialize the chained caller to the SHA-2 fused signing and recovery schedules. -/
def LayerCalls.of_wide (hv : p.Valid)
    (calls : LayerCalls p input sk pk active out (WideSign p) (ForsRecovery p) (WideXmss p)) :
    LayerCalls p input sk pk active out := by
  apply LayerCalls.of_scatter hv
  apply LayerCalls.of_recovery
  exact { calls with
    signs := fun j hj => (calls.signs j hj).scatter hv
    nextRoot := by
      intro j hj
      have step := calls.nextRoot j hj
      unfold RootHandoff at step ⊢
      by_cases live : j<active
      · simpa [live] using (show WideXmss p _ _ _ _ _ _ from by simpa [live] using step).recovery hv
      · simpa [live] using step }

/-- Beginning with the source planner and the actual message trace removes
    any assumption that WOTS was invoked on the ideal FIPS message. -/
theorem source_chained_return {N : Usize} {computed : Result (TypedPlan N)}
    (p : Spec.Params) (valid : p.Valid) (message key randomness : Spec.Bytes)
    (hit : Option (List Spec.Bytes)) (reported : Usize) (positive : 0<reported.val) :
    let input := signInputs p message key randomness
    let sk := Spec.block p key 0
    let pk := Spec.block p key 2
    let active := activeLayers p hit
    let total := p.k*(1+p.a)
    ∀ raw : Execution computed pool limit (active*p.hp) total,
      (computed ⦃ jobs => SourcePlan jobs (active*p.hp+total)
        (desired p input.md sk pk input.address input.tree input.leaf hit) ⦄) →
      limit=requestedWorkers reported raw.jobs.length → raw.allocations.bits=64 → 0<N.val →
      ∀ calls : LayerCalls p input sk pk active raw.out,
      let last := calls.state p.d
      ∀ (result : Nat) (frame : Nat → UInt8) (payload : Nat → BitVec 8),
      WordStored frame result last.header.capacity → WordStored frame (result+8) last.header.pointer →
      WordStored frame (result+16) last.header.length →
      (∀ i<last.header.length, payload (last.header.pointer+i)=last.memory (last.header.pointer+i)) →
      (SignatureBuffer.mk (readHeader frame result) payload).readback=Spec.slhSignInternal p message key randomness := by
  intro input sk pk active total raw prepared selected apple width calls last result frame payload cap ptr len kept
  obtain ⟨jobs,ran,bounds,plan,cover,packed⟩ := spec_imp_exists prepared
  have same : jobs=raw.jobs := by simpa using ran.symm.trans raw.queue
  subst jobs
  obtain ⟨run,steps⟩ := instruction_witness raw.jobs
  have pos : 0<limit := by rw [selected];exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have num : ParallelKeygenHost.participants pool limit≤limit := by
    unfold ParallelKeygenHost.participants
    split
    · have := Nat.min_le_left (limit-1) pool.spawned
      omega
    · omega
  have fitRequest := bounded_counter raw.jobs bounds reported
  have room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max := by omega
  have shape : p.h/p.d=p.hp := by rw [valid.h_eq,Nat.mul_div_cancel_left _ (by have := valid.d_ge; omega)]
  have bounded : input.leaf<2^p.hp := by
    dsimp only [input,signInputs,Spec.digestLeaf]
    rw [shape];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨parts,read,flat,_⟩ := execution_fors_output p input.md sk pk input.address input.tree input.leaf
    hit raw run steps room plan cover packed apple width
  have sameRows := Option.some.inj (read.symm.trans calls.readForest)
  rw [sameRows] at flat
  have stored := chained_layers p valid input.randomizer input.md sk pk input.address input.tree input.leaf
    bounded hit raw run steps room plan cover packed apple width calls.first calls.empty calls.ready calls.state
    calls.forest calls.readForest calls.initialAppend calls.wots calls.rows calls.reads calls.root
    (flat ▸ calls.initialRoot) calls.signs calls.append calls.nextRoot
  exact (SignatureBuffer.returned_bytes stored result frame payload cap ptr len kept).2.2

/-- Compose the generated cache root, physical signing execution, returned
    vector and verifier. Signature equality follows from the observed calls. -/
theorem generated_source_round_trip {N : Usize} {computed : Result (TypedPlan N)}
    (p : Spec.Params) (valid : p.Valid) (seed prf pub : Spec.Bytes)
    (hs : seed.length=p.n) (hr : prf.length=p.n) (hp : pub.length=p.n)
    (nodes : List Spec.Bytes)
    (tree : slhdsa.cache.endtoend.SpecTreeOk p seed pub {Spec.Adrs.zero with layer := p.d-1} nodes)
    (view : TreeView p.n nodes) (message context randomness : Spec.Bytes) (short : context.length≤255)
    (hit : Option (List Spec.Bytes)) (reported : Usize) (positive : 0<reported.val) :
    let lastNode := BitVec.ofNat 64 view.base + BitVec.ofNat 64 nodes.length*BitVec.ofNat 64 p.n -
      BitVec.ofNat 64 p.n
    let root := (List.range p.n).map fun k => view.memory ((lastNode+BitVec.ofNat 64 k).toNat)
    let key := seed++prf++pub++root
    let publicKey := pub++root
    let input := signInputs p (Spec.withContext message context) key randomness
    let sk := Spec.block p key 0
    let pk := Spec.block p key 2
    let active := activeLayers p hit
    let total := p.k*(1+p.a)
    ∀ raw : Execution computed pool limit (active*p.hp) total,
      (computed ⦃ jobs => SourcePlan jobs (active*p.hp+total)
        (desired p input.md sk pk input.address input.tree input.leaf hit) ⦄) →
      limit=requestedWorkers reported raw.jobs.length → raw.allocations.bits=64 → 0<N.val →
      ∀ calls : LayerCalls p input sk pk active raw.out,
      let last := calls.state p.d
      ∀ (result : Nat) (frame : Nat → UInt8) (payload : Nat → BitVec 8),
      WordStored frame result last.header.capacity → WordStored frame (result+8) last.header.pointer →
      WordStored frame (result+16) last.header.length →
      (∀ i<last.header.length, payload (last.header.pointer+i)=last.memory (last.header.pointer+i)) →
      let signature := (SignatureBuffer.mk (readHeader frame result) payload).readback
      (key,publicKey)=Spec.slhKeygenInternal p seed prf pub ∧
        signature=Spec.slhSignInternal p (Spec.withContext message context) key randomness ∧
        Spec.slhVerify p message signature context publicKey=true := by
  intro lastNode root key publicKey input sk pk active total raw plan selected apple width calls last
    result frame payload cap ptr len kept signature
  have signed := source_chained_return p valid (Spec.withContext message context) key randomness hit reported
    positive raw plan selected apple width calls result frame payload cap ptr len kept
  obtain ⟨generated,accepts⟩ := generated_cache_round_trip p valid seed prf pub hs hr hp nodes tree view
  exact ⟨generated,signed,accepts message context randomness signature short signed⟩

end AppleAllocator
end CacheopsRust.cache.parallelSign
