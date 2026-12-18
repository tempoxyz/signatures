import Parallel.CachePhysicalRuntime
import Parallel.CacheLayerWots
import Parallel.OnceRead
import Parallel.CacheTickets

namespace CacheopsRust.cache.parallelSign

/-- Equality between the base and the end of an array means there are no
records, provided its stride is positive. -/
theorem fors_empty_cursor (base stride count : Nat) (positive : 0 < stride) :
    base = base+count*stride ↔ count=0 := by
  constructor
  · intro equal
    by_cases empty : count=0
    · exact empty
    · have size := Nat.mul_pos (Nat.pos_of_ne_zero empty) positive
      omega
  · rintro rfl
    simp

/-- A FORS read advances the same pointer by one whole record. The terminal
test checks exactly the final row, including on a representable machine
word. The positive-stride premise excludes any alias between row cursors. -/
theorem fors_cursor_step (base stride count i bits : Nat) (positive : 0 < stride)
    (hasRow : i < count) (bounded : base+count*stride < 2^bits) :
    base+i*stride < base+count*stride ∧
    base+i*stride+stride = base+(i+1)*stride ∧
    base+(i+1)*stride < 2^bits ∧
    (base+(i+1)*stride = base+count*stride ↔ i+1=count) := by
  have before := Nat.mul_lt_mul_of_pos_right hasRow positive
  have last : (i+1)*stride ≤ count*stride :=
    Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hasRow)
  refine ⟨by omega,by rw [Nat.succ_mul,Nat.add_assoc],
    Nat.lt_of_le_of_lt (Nat.add_le_add_left last base) bounded,?_⟩
  constructor
  · intro equal
    by_cases earlier : i+1<count
    · have smaller := Nat.mul_lt_mul_of_pos_right earlier positive
      omega
    · omega
  · intro equal
    rw [equal]

/-- The scalar builder's byte count and node count reach zero together.
The current count can subtract one digest without wrapping, and the exact
digest interval written by this iteration ends inside the leaf prefix. -/
theorem builder_leaf_step (width count i : Nat) (positive : 0 < width)
    (hasLeaf : i < count) :
    width ≤ (count-i)*width ∧
    (count-i)*width-width = (count-(i+1))*width ∧
    (i*width+width ≤ count*width) ∧
    ((count-(i+1))*width = 0 ↔ i+1=count) := by
  have remaining : count-i = (count-(i+1))+1 := by omega
  have split : (count-i)*width = (count-(i+1))*width+width := by
    rw [remaining, Nat.add_mul, Nat.one_mul]
  have written := Nat.mul_le_mul_right width (show i+1 ≤ count by omega)
  rw [Nat.add_mul, Nat.one_mul] at written
  refine ⟨by omega, by omega, written, ?_⟩
  rw [Nat.mul_eq_zero]
  omega

/-- The two children of a parent occupy consecutive positions in the
previous level. The byte interval of the parent's write lies entirely after
both children and inside the tree allocation. -/
theorem builder_parent_ranges (hp z i width : Nat) (positive : 0 < z)
    (bounded : z ≤ hp) (hasParent : i < 2^(hp-z)) :
    let size := 2^(hp+1)
    let prev := size-2^(hp+1-(z-1))
    let cur := size-2^(hp+1-z)
    (prev+2*i+2)*width ≤ (cur+i)*width ∧ (cur+i+1)*width ≤ (size-1)*width := by
  dsimp only
  have prevExp : hp+1-(z-1) = (hp-z)+2 := by omega
  have curExp : hp+1-z = (hp-z)+1 := by omega
  have enough : 2^((hp-z)+2) ≤ 2^(hp+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have pairs : 0 < 2^(hp-z) := Nat.two_pow_pos _
  rw [prevExp, curExp, Nat.pow_add, Nat.pow_add]
  rw [Nat.pow_add] at enough
  norm_num at enough ⊢
  exact ⟨Nat.mul_le_mul_right width (by omega), Nat.mul_le_mul_right width (by omega)⟩

/-- The native decision to skip publication below height four and clamp
the ready thread count selects the same sequential cases as the source. -/
theorem builder_pool_route (hp threads : Nat) :
    (2^hp < 16 ∨ min threads (2^hp/4) < 2) ↔ hp < 4 ∨ threads < 2 := by
  by_cases small : hp < 4
  · have upper : 2^hp ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    have fewer : 2^hp < 16 := by omega
    simp [small, fewer]
  · have lower : 2^4 ≤ 2^hp := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases unclamped : threads ≤ 2^hp/4
    · rw [Nat.min_eq_left unclamped]
      omega
    · rw [Nat.min_eq_right (by omega : 2^hp/4 ≤ threads)]
      omega

open ParallelOnceRead in
/-- A normally returning cold initializer exposes the published worker count
to the same routing decision used after a ready observation. -/
theorem builder_cold_pool_route (hp workers : Nat) {actions}
    {after : Uncontended Nat} (normal : Uncontended.Initialize workers .empty actions after none) :
    after.word = 0 ∧ after.published = some workers ∧
      ((2^hp < 16 ∨ min workers (2^hp/4) < 2) ↔ hp < 4 ∨ workers < 2) := by
  have visible : after.published = some workers := congrArg Prod.fst normal.effects
  refine ⟨?_,visible,builder_pool_route hp workers⟩
  cases normal
  rfl

open ParallelOnceRead in
/-- The callback's default count on a failed probe always routes to
sequential fill after publication. -/
theorem builder_failed_worker_probe (hp : Nat) {actions}
    {after : Uncontended Nat} (normal : Uncontended.Initialize 1 .empty actions after none) :
    after.word = 0 ∧ after.published = some 1 ∧
      (2^hp < 16 ∨ min 1 (2^hp/4) < 2) := by
  obtain ⟨ready,value,route⟩ := builder_cold_pool_route hp 1 normal
  exact ⟨ready,value,route.mpr (Or.inr (by decide))⟩

/-- Supported cache geometries fit the native tree count and signed
allocation-size guards. -/
theorem builder_allocation_fits (hp width : Nat) (heightBound : hp ≤ 9)
    (widthBound : width ≤ 32) :
    let count := 2^(hp+1)-1
    count < 2^10 ∧ width*count < 2^31 := by
  dsimp only
  have extent : 2^(hp+1) ≤ 2^10 := Nat.pow_le_pow_right (by decide) (by omega)
  have count : 2^(hp+1)-1 < 2^10 := by omega
  have bytes := Nat.mul_le_mul widthBound (Nat.le_of_lt count)
  exact ⟨count, by omega⟩

open Aeneas Aeneas.Std in
/-- The contiguous zero allocation has the byte layout of the repeated
zero elements passed to the source Vec constructor. -/
theorem builder_zero_vec_bytes (count width : Nat) :
    (List.replicate count (List.replicate width 0#u8)).flatten =
      List.replicate (width*count) 0#u8 := by
  simp [Nat.mul_comm]

/-- The chunk planner's minimum chunk size bounds the slot allocation. -/
theorem builder_chunk_count_bound (leaves chunk : Nat) (limit : leaves ≤ 512)
    (minimum : 4 ≤ chunk) :
    (leaves+chunk-1)/chunk ≤ 128 := by
  have small : (leaves+chunk-1)/chunk < 129 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- The positive constructor batches use at most 64 elements once the
parallel planner has admitted at least two participants. -/
theorem builder_chunk_max (leaves workers : Nat) (limit : leaves ≤ 512)
    (workersMin : 2 ≤ workers) :
    max (leaves/(4*workers)) 4 ≤ 64 := by
  have quotient : leaves/(4*workers) < 65 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- A positive constructor batch fits the signed byte-size guard. Each
allocated byte lies in one of the width-byte rows initialized by the loop. -/
theorem builder_chunk_allocation_bytes (leaves workers length width : Nat)
    (limit : leaves ≤ 512) (workersMin : 2 ≤ workers)
    (live : 0 < length) (within : length ≤ max (leaves/(4*workers)) 4)
    (widthPos : 0 < width) (widthCap : width ≤ 32) :
    0 < length*width ∧ length*width ≤ 2048 ∧
      ∀ offset < length*width, ∃ row < length, ∃ byte < width, offset = row*width+byte := by
  have lengthCap := within.trans (builder_chunk_max leaves workers limit workersMin)
  have bytesCap := Nat.mul_le_mul lengthCap widthCap
  refine ⟨Nat.mul_pos live widthPos, by omega, ?_⟩
  intro offset bounded
  refine ⟨offset/width, (Nat.div_lt_iff_lt_mul widthPos).mpr bounded,
    offset%width, Nat.mod_lt _ widthPos, ?_⟩
  simpa [Nat.mul_comm] using (Nat.div_add_mod offset width).symm

/-- A claim can notify only spawned workers, and its outstanding count
fits in either scalar target's native word. -/
theorem builder_worker_handoff (selected spawned : Nat) (cap : selected ≤ 128) :
    let workers := min (selected-1) spawned
    workers ≤ spawned ∧ 2*workers ≤ 254 ∧
      (workers = 0 ↔ selected ≤ 1 ∨ spawned = 0) := by
  have selectedBound := Nat.min_le_left (selected-1) spawned
  have spawnedBound := Nat.min_le_right (selected-1) spawned
  refine ⟨spawnedBound, by omega, ?_⟩
  by_cases fewer : selected-1 ≤ spawned
  · rw [Nat.min_eq_left fewer]
    omega
  · rw [Nat.min_eq_right (by omega : spawned ≤ selected-1)]
    omega

/-- Accumulating the prior parked bits from each worker-slot exchange
selects the wake path exactly when any selected worker was parked. -/
theorem builder_notify_fold (prior : List Nat) (seen : Bool) :
    prior.foldl (fun notify state => notify || state == 1) seen =
      (seen || prior.any (· == 1)) := by
  induction prior generalizing seen with
  | nil => simp
  | cons state rest ih =>
      simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

/-- A single condition-variable notification changes the sequence word
even when the 32-bit increment wraps. -/
theorem builder_notify_sequence (sequence : UInt32) :
    (sequence+1).toNat = (sequence.toNat+1) % 2^32 ∧ sequence+1 ≠ sequence := by
  have step : (sequence+1).toNat = (sequence.toNat+1) % 2^32 := by
    simp [UInt32.toNat_add]
  refine ⟨step,?_⟩
  intro equal
  have same := congrArg UInt32.toNat equal
  rw [step] at same
  have bound : sequence.toNat < 2^32 := sequence.toNat_lt
  omega

/-- At most one productive increment per chunk and one terminating increment
per participant keep the relaxed ticket counter in range. -/
theorem builder_claim_counter_bound (leaves chunk selected spawned productive exits : Nat)
    (leavesCap : leaves ≤ 512) (chunkMin : 4 ≤ chunk) (selectedCap : selected ≤ 128)
    (productiveCap : productive ≤ (leaves+chunk-1)/chunk)
    (exitCap : exits ≤ min (selected-1) spawned+1) :
    productive+exits ≤ 256 ∧ productive+exits < 2^32 := by
  have chunks := builder_chunk_count_bound leaves chunk leavesCap chunkMin
  have workers := (builder_worker_handoff selected spawned selectedCap).2.1
  omega

/-- Each admitted ticket yields a nonempty range contained in the leaf
allocation. The unchecked candidate end fits in either native word. -/
theorem builder_chunk_range (leaves chunk ticket : Nat) (positive : 0 < chunk)
    (leavesCap : leaves ≤ 512) (chunkCap : chunk ≤ 512)
    (admitted : ticket < (leaves+chunk-1)/chunk) :
    let first := ticket*chunk
    let last := min (first+chunk) leaves
    first < last ∧ last ≤ leaves ∧ last-first ≤ chunk ∧ first+chunk < 2^32 := by
  dsimp only
  have reach := (Nat.le_div_iff_mul_le positive).mp
    (show ticket+1 ≤ (leaves+chunk-1)/chunk by omega)
  rw [Nat.add_mul, Nat.one_mul] at reach
  have leafLast := Nat.min_le_right (ticket*chunk+chunk) leaves
  have chunkLast := Nat.min_le_left (ticket*chunk+chunk) leaves
  exact ⟨Nat.lt_min.mpr ⟨by omega, by omega⟩, leafLast, by omega, by omega⟩

/-- The WOTS keypair index is the global leaf number while the digest write
uses the offset relative to the current chunk allocation. -/
theorem builder_chunk_leaf_geometry (leaves chunk ticket width localRow : Nat)
    (positive : 0 < chunk) (widthPos : 0 < width)
    (leavesCap : leaves ≤ 512) (chunkCap : chunk ≤ 512)
    (admitted : ticket < (leaves+chunk-1)/chunk)
    (live : localRow < min (ticket*chunk+chunk) leaves-ticket*chunk) :
    ticket*chunk+localRow < leaves ∧
      localRow*width+width ≤ (min (ticket*chunk+chunk) leaves-ticket*chunk)*width := by
  have span := builder_chunk_range leaves chunk ticket positive leavesCap chunkCap admitted
  dsimp only at span
  refine ⟨by omega, ?_⟩
  exact (builder_leaf_step width _ localRow widthPos live).2.2.1

/-- In a projected constructor history, the native comparison against the
slot count selects exactly the next unissued chunk. An exhausted callback
still consumes its terminating increment within the same word bound. -/
theorem builder_ticket_projection {S V : Type} [DecidableEq S]
    {jobs : List (List (S × V))} {workers : Nat} {st : ParallelCached.Tickets.State S V}
    (run : ParallelCached.Tickets.Reach jobs workers st) (leaves chunk selected spawned : Nat)
    (leavesCap : leaves ≤ 512) (chunkMin : 4 ≤ chunk) (selectedCap : selected ≤ 128)
    (count : jobs.length = (leaves+chunk-1)/chunk)
    (participants : workers ≤ min (selected-1) spawned+1) :
    st.counter ≤ 256 ∧ (st.counter < jobs.length ↔ st.issued < jobs.length) ∧
      (st.counter < jobs.length → st.counter = st.issued) := by
  have cap := builder_claim_counter_bound leaves chunk selected spawned jobs.length workers
    leavesCap chunkMin selectedCap (by omega) participants
  have ⟨balance,issued,early⟩ := ParallelCached.Tickets.counter_exact run
  have decision := (ParallelCached.Tickets.fetch_bound run cap.2).2
  exact ⟨by omega, decision, fun ready => (early (decision.mp ready)).1⟩

/-- The whole state word lies inside its slot, and the slot lies inside the
allocated extent. Distinct slots have disjoint state-word ranges. -/
theorem builder_slot_flag_span (i count stride flag : Nat) (live : i < count)
    (fits : flag+4 ≤ stride) :
    i*stride+flag+4 ≤ (i+1)*stride ∧ (i+1)*stride ≤ count*stride ∧
      ∀ j, i < j → i*stride+flag+4 ≤ j*stride+flag := by
  have localBound : i*stride+flag+4 ≤ (i+1)*stride := by
    rw [Nat.succ_mul]
    omega
  refine ⟨localBound,Nat.mul_le_mul_right stride (by omega),?_⟩
  intro j earlier
  have next := Nat.mul_le_mul_right stride (show i+1 ≤ j by omega)
  omega

/-- The consumed iterator's allocation layout is the same as its original
slot vector. The scaled capacity fits both native words without wrapping. -/
theorem builder_slot_array_deallocation (bits shift alignment capacity : Nat)
    (machine : (bits = 32 ∧ shift = 4 ∧ alignment = 4) ∨
               (bits = 64 ∧ shift = 5 ∧ alignment = 8))
    (bounded : capacity ≤ 128) :
    let bytes := (BitVec.ofNat bits capacity <<< shift).toNat
    bytes = capacity*(4*alignment) ∧ bytes % alignment = 0 ∧
      (bytes = 0 ↔ capacity = 0) := by
  rcases machine with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have cap : capacity < 2^32 := by omega
    have extent : capacity*16 < 2^32 := by omega
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt cap, Nat.shiftLeft_eq, Nat.reducePow]
    omega
  · have cap : capacity < 2^64 := by omega
    have extent : capacity*32 < 2^64 := by omega
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt cap, Nat.shiftLeft_eq, Nat.reducePow]
    omega

theorem builder_unwind_suffix (slot count stride : Nat) (inBounds : slot < count) :
    (slot+1)*stride+(count-(slot+1))*stride = count*stride ∧
      ∀ consumed remaining, consumed ≤ slot → slot < remaining →
        (consumed+1)*stride ≤ remaining*stride := by
  constructor
  · rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega : slot+1 ≤ count)]
  · intro consumed remaining before after
    exact Nat.mul_le_mul_right stride (by omega)

/-- The native increment before missing-slot unwind accounts for the extracted
slot without wrapping, including when it advances to the original end. -/
theorem builder_missing_slot_advance (bits slot count : Nat)
    (machine : bits = 32 ∨ bits = 64) (inBounds : slot < count) (bound : count ≤ 128) :
    let next := (BitVec.ofNat bits slot + 1).toNat
    next = slot+1 ∧ next ≤ count := by
  have wide : 128 < 2^bits := by rcases machine with rfl | rfl <;> decide
  have one : (1 : BitVec bits).toNat = 1 := by
    change 1 % 2^bits = 1
    exact Nat.mod_eq_of_lt (by omega)
  have slotFits : slot < 2^bits := by omega
  have nextFits : slot+1 < 2^bits := by omega
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt slotFits, one, Nat.mod_eq_of_lt nextFits]
  exact ⟨rfl,by omega⟩

/-- Each builder ticket publishes one Vec to its own Once slot. The last
    Vec stops at the final leaf, even when its nominal chunk extends beyond it. -/
def builderRows (leaf : Nat → V) (leaves chunk ticket : Nat) : List V :=
  (List.range (min ((ticket+1)*chunk) leaves-ticket*chunk)).map (fun j => leaf (ticket*chunk+j))

def builderJobs (leaf : Nat → V) (leaves chunk : Nat) :=
  (List.range ((leaves+chunk-1)/chunk)).map (fun t => [(t,builderRows leaf leaves chunk t)])

/-- The constructor's dispatch postcondition. Every physical slot index
    has exactly the clipped Vec of WOTS leaves expected at copy-out. -/
theorem builder_joined_slot (leaf : Nat → V) (leaves chunk workers : Nat)
    (participates : 0<workers)
    (run : ParallelCached.Tickets.Reach (builderJobs leaf leaves chunk) workers st)
    (stopped : ¬∃ next, ParallelCached.Tickets.Step (builderJobs leaf leaves chunk) st next)
    (ticket : Nat) (inside : ticket < (leaves+chunk-1)/chunk) :
    st.cells ticket = some (builderRows leaf leaves chunk ticket) := by
  let jobs := builderJobs leaf leaves chunk
  have owns : (jobs.flatten.map Prod.fst).Nodup := by
    simpa [jobs,builderJobs,← List.flatMap_def,List.map_flatMap] using
      List.nodup_range (n:=(leaves+chunk-1)/chunk)
  have done := (ParallelCached.Tickets.maximal_join run participates owns stopped).2.2
  apply (ParallelCached.joined done ticket _).2
  refine ⟨ticket,by simpa [builderJobs] using inside,?_⟩
  simp [ParallelCached.Tickets.writes,builderJobs,List.getElem?_map,List.getElem?_range inside]

/-- Every global leaf read after a maximal ticket execution returns its
    own worker-produced value, across arbitrary interleavings and clipping. -/
theorem builder_joined_leaf (leaf : Nat → V) (leaves chunk : Nat) (positive : 0<chunk)
    (workers : Nat) (participates : 0<workers)
    (run : ParallelCached.Tickets.Reach (builderJobs leaf leaves chunk) workers st)
    (stopped : ¬∃ next, ParallelCached.Tickets.Step (builderJobs leaf leaves chunk) st next)
    (i : Nat) (live : i<leaves) :
    (st.cells (i/chunk)).bind (fun rows => rows[i%chunk]?) = some (leaf i) := by
  have used : i/chunk*chunk ≤ i := Nat.div_mul_le_self i chunk
  have localRow := Nat.mod_lt i positive
  have coordinate := Nat.div_add_mod i chunk
  rw [Nat.mul_comm chunk (i/chunk)] at coordinate
  have fits : i/chunk < (leaves+chunk-1)/chunk := by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le positive).2
    rw [Nat.succ_mul]
    omega
  have cell := builder_joined_slot leaf leaves chunk workers participates run stopped (i/chunk) fits
  have inside : i%chunk < min ((i/chunk+1)*chunk) leaves - i/chunk*chunk := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [cell]
  simp [builderRows,List.getElem?_map,List.getElem?_range inside,coordinate]

private theorem builder_prefix (leaf : Nat → V) (leaves chunk t : Nat) :
    (List.range t).flatMap (builderRows leaf leaves chunk) =
      (List.range (min (t*chunk) leaves)).map leaf := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih]
    let stop := min ((t+1)*chunk) leaves
    change _ ++ (List.range (stop-t*chunk)).map _ = (List.range stop).map leaf
    have growth : t*chunk ≤ (t+1)*chunk := by rw [Nat.add_mul,Nat.one_mul]; omega
    by_cases before : t*chunk ≤ leaves
    · rw [Nat.min_eq_left before]
      have split : stop = t*chunk + (stop-t*chunk) := by dsimp [stop]; omega
      conv_rhs => rw [split,List.range_add,List.map_append,List.map_map]
      rfl
    · have atEnd : stop = leaves := by dsimp [stop]; omega
      simp [atEnd,Nat.min_eq_right (by omega : leaves ≤ t*chunk),Nat.sub_eq_zero_of_le (by omega : leaves ≤ t*chunk)]

/-- Concatenating the joined Vecs in slot order recovers the whole leaf array
    in global keypair order, regardless of publication order. -/
theorem builder_joined_array (leaf : Nat → V) (leaves chunk workers : Nat)
    (positive : 0<chunk) (participates : 0<workers)
    (run : ParallelCached.Tickets.Reach (builderJobs leaf leaves chunk) workers st)
    (stopped : ¬∃ next, ParallelCached.Tickets.Step (builderJobs leaf leaves chunk) st next) :
    (List.range ((leaves+chunk-1)/chunk)).flatMap (fun i => (st.cells i).getD []) =
      (List.range leaves).map leaf := by
  let total := (leaves+chunk-1)/chunk
  have same (i : Nat) (inside : i ∈ List.range total) :
      (st.cells i).getD [] = builderRows leaf leaves chunk i := by
    rw [builder_joined_slot leaf leaves chunk workers participates run stopped i (List.mem_range.mp inside)]
    rfl
  have endBound : leaves ≤ total*chunk := by
    have div := Nat.div_add_mod (leaves+chunk-1) chunk
    have rem := Nat.mod_lt (leaves+chunk-1) positive
    dsimp [total]
    rw [Nat.mul_comm chunk] at div
    omega
  change (List.range total).flatMap _ = _
  rw [List.flatMap_congr (fun i hi => same i hi),builder_prefix,Nat.min_eq_right endBound]

/-- The native copy-out comparison sees the exact endpoint for normal
chunks and for the one-past-end bounds fixture. -/
theorem builder_copy_endpoint (bits start length leaves : Nat)
    (machine : bits = 32 ∨ bits = 64) (startBound : start ≤ leaves)
    (leavesBound : leaves ≤ 512) (lengthBound : length ≤ 513) :
    let stop := BitVec.ofNat bits start + BitVec.ofNat bits length
    stop.toNat = start+length ∧ (BitVec.ofNat bits leaves < stop ↔ leaves < start+length) := by
  have wide : 1025 < 2^bits := by rcases machine with rfl | rfl <;> decide
  have startFits : start < 2^bits := by omega
  have lengthFits : length < 2^bits := by omega
  have leavesFit : leaves < 2^bits := by omega
  have stopFits : start+length < 2^bits := by omega
  have stop : (BitVec.ofNat bits start + BitVec.ofNat bits length).toNat = start+length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt startFits,
      Nat.mod_eq_of_lt lengthFits, Nat.mod_eq_of_lt stopFits]
  dsimp only
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt leavesFit, stop]
  simp

open ParallelOnceRead in
/-- For either scalar word size the batch capacity denotes a present Vec.
The uncontended publication transfers the same descriptor and the caller's
all-ones marker decodes as a consumed option. -/
theorem builder_chunk_option (bits length address retries : Nat)
    (wordBits : bits = 32 ∨ bits = 64) (capacity : length ≤ 64) :
    let descriptor := (length,address,length)
    let decode := fun header => if header = 2^bits-1 then none else some (header,address,length)
    decode length = some descriptor ∧ decode (2^bits-1) = none ∧
      Uncontended.Initialize descriptor .empty
        (List.replicate retries .retry ++ [.claim,.write,.release]) (.complete descriptor) none := by
  have present : length ≠ 2^bits-1 := by
    rcases wordBits with rfl | rfl <;> norm_num <;> omega
  exact ⟨by simp [present], by simp, Uncontended.Initialize.uncontended _ _⟩

/-- With a valid height, the unsigned flat-index check is exactly the
condition that the requested layer is active. -/
theorem xmss_slot_bound (active hp layer height : Nat) (hasHeight : height < hp) :
    layer*hp+height < active*hp ↔ layer < active := by
  constructor
  · intro within
    by_cases earlier : layer < active
    · exact earlier
    · have beyond := Nat.mul_le_mul_right hp (Nat.le_of_not_gt earlier)
      omega
  · intro earlier
    have bound := Nat.mul_le_mul_right hp (Nat.succ_le_of_lt earlier)
    rw [Nat.succ_mul] at bound
    omega

theorem xmss_index_fits (active hp layer height bits : Nat) (hasHeight : height < hp)
    (hasLayer : layer < active) (capacity : active*hp < 2^bits) :
    layer*hp < 2^bits ∧ layer*hp+height < 2^bits := by
  have inside := (xmss_slot_bound active hp layer height hasHeight).mpr hasLayer
  exact ⟨by omega,inside.trans capacity⟩

/-- The flattened index accepted by the XMSS guard resolves to that layer
and height in the physical XMSS allocation. -/
theorem PhysicalReturn.xmss_cell (out : PhysicalReturn N)
    (active hp layer height : Nat) (hasHeight : height < hp) (hasLayer : layer < active) :
    out.cellBase (active*hp) (layer*hp+height) = out.xmss.base+(layer*hp+height)*out.xmss.stride := by
  have inside := (xmss_slot_bound active hp layer height hasHeight).mpr hasLayer
  simp [PhysicalReturn.cellBase,PhysicalReturn.arrayAt,inside]

/-- A FORS iterator's row corresponds to the flattened destination passed
over from the worker planner. -/
theorem PhysicalReturn.fors_cell (out : PhysicalReturn N) (xmssCount row : Nat) :
    out.cellBase xmssCount (xmssCount+row) = out.fors.base+row*out.fors.stride := by
  have enough : ¬xmssCount+row < xmssCount := by omega
  simp [PhysicalReturn.cellBase,PhysicalReturn.arrayAt,enough]

/-- The signature append uses the current length as the byte offset. On
the fast path, the unsigned subtraction denotes actual spare capacity.
On either path, the committed length fits and exposes exactly the prefix
and the copied payload, regardless of the contents of the unused tail. -/
theorem signature_payload_append (base limit : Nat)
    (before spare : List Aeneas.Std.U8) (payload : List Aeneas.Std.U8)
    (room : payload.length ≤ (before++spare).length-before.length)
    (live : base+(before++spare).length < limit) :
    base+before.length+payload.length < limit ∧
      (slhdsa.ParallelCachedRead.copyBytes (before++spare) before.length payload).take
        (before.length+payload.length) = before++payload := by
  have enough : payload.length ≤ spare.length := by simpa using room
  constructor
  · simp only [List.length_append] at live
    omega
  · rw [slhdsa.ParallelCachedRead.copy_reserved _ _ _ enough,
      ← show (before++payload).length = before.length+payload.length by simp,
      List.take_left]

private theorem flattened_digest_length {Byte : Type} (n : Nat) (rows : List (List Byte))
    (row_width : ∀ row ∈ rows, row.length = n) : rows.flatten.length = rows.length*n := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have head := row_width row (by simp)
    have tail : ∀ v ∈ rest, v.length = n := fun v hv => row_width v (by simp [hv])
    rw [List.flatten_cons, List.length_append, head, ih tail, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem committed_suffix {Byte : Type} (before after : List Byte) :
    ((before++after).drop before.length).take ((before++after).length-before.length) = after := by
  rw [List.drop_left, List.length_append, Nat.add_sub_cancel_left, List.take_length]

/-- After the randomizer and the ordered FORS rows have been committed,
the pointer and length used for recovery describe exactly the FORS rows.
For an empty table the pointer is the vector end and the slice is empty. -/
theorem fors_recovery_slice {Byte : Type} (base n limit : Nat)
    (randomizer : List Byte) (rows : List (List Byte))
    (prefix_width : randomizer.length = n)
    (row_width : ∀ row ∈ rows, row.length = n)
    (live : base+(1+rows.length)*n < limit) :
    let sig := randomizer++rows.flatten
    base+n < limit ∧ n ≤ sig.length ∧ sig.length-n = rows.length*n ∧
      (sig.drop n).take (sig.length-n) = rows.flatten := by
  have flattened := flattened_digest_length n rows row_width
  have within : base+n < limit := by
    rw [Nat.add_mul, Nat.one_mul] at live
    omega
  dsimp only
  refine ⟨within, by simp [prefix_width], by simp [prefix_width, flattened], ?_⟩
  simpa only [prefix_width] using committed_suffix randomizer rows.flatten

/-- The saved length and final auth commit select exactly the WOTS bytes
followed by the ordered authentication rows. -/
theorem xmss_recovery_slice {Byte : Type} (base n hp limit : Nat)
    (before wots : List Byte) (auth : List (List Byte))
    (wots_width : wots.length = (2*n+3)*n)
    (height : auth.length = hp) (row_width : ∀ row ∈ auth, row.length = n)
    (live : base+before.length+(2*n+3+hp)*n < limit) :
    let sig := before++(wots++auth.flatten)
    base+before.length < limit ∧ before.length ≤ sig.length ∧
      sig.length-before.length = (2*n+3+hp)*n ∧
      (sig.drop before.length).take (sig.length-before.length) = wots++auth.flatten := by
  have width : (wots++auth.flatten).length = (2*n+3+hp)*n := by
    simp only [List.length_append, wots_width, flattened_digest_length n auth row_width, height,
      Nat.add_mul]
  refine ⟨by omega, by simp, ?_, committed_suffix before _⟩
  simp [width]

/-- The pointer and enumeration count describe the same layer record.
The leaf word follows the address bytes in that record. -/
theorem layer_cursor_readback (base stride addrSize count j bits : Nat)
    (shape : 0 < addrSize ∧ addrSize+4 ≤ stride) (atOrBefore : j ≤ count)
    (live : base+count*stride < 2^bits) :
    let cursor := base+j*stride
    let endPtr := base+count*stride
    (cursor ≠ endPtr ↔ j < count) ∧
      (j < count → cursor+addrSize+4 ≤ base+(j+1)*stride ∧
        cursor+stride = base+(j+1)*stride ∧
        cursor+stride < 2^bits ∧
        (cursor+stride = endPtr ↔ j+1 = count) ∧
        (cursor+stride < endPtr ↔ j+1 < count)) := by
  have positive : 0 < stride := by omega
  dsimp only
  constructor
  · constructor
    · intro h
      by_contra! beyond
      have last : j = count := by omega
      exact h (by rw [last])
    · intro h
      exact ne_of_lt (fors_cursor_step base stride count j bits positive h live).1
  · intro h
    obtain ⟨_,next,bounded,last⟩ := fors_cursor_step base stride count j bits positive h live
    have nextLe : j+1 ≤ count := by omega
    have nextPtrLe := Nat.add_le_add_left (Nat.mul_le_mul_right stride nextLe) base
    have endEq : base+j*stride+stride = base+count*stride ↔ j+1 = count := by
      rw [next]
      exact last
    refine ⟨by omega,next,by omega,endEq,?_⟩
    constructor
    · intro before
      have notLast : j+1 ≠ count := fun eq => (Nat.ne_of_lt before) (endEq.mpr eq)
      omega
    · intro before
      have beforePtr := Nat.mul_lt_mul_of_pos_right before positive
      omega

/-- The producer uses the low six bits of the shift count and derives
the leaf mask by complementing a shifted all-ones word. At the supported
layer heights, these are the source table's tree and leaf operations. -/
theorem layer_producer_step (tree : BitVec 64) (hp : Nat) (h : hp ≤ 9) :
    let shift := hp &&& 63
    let mask := ~~~ ((-1 : BitVec 64) <<< shift)
    ((tree >>> shift).toNat, ((tree &&& mask).setWidth 32).toNat) =
      (tree.toNat >>> hp, tree.toNat % 2^hp) := by
  have amount : hp &&& 63 = hp := by interval_cases hp <;> decide
  have mask : (~~~ ((-1 : BitVec 64) <<< hp)).toNat = 2^hp-1 := by
    interval_cases hp <;> decide
  have width : 2^hp ≤ 2^32 := Nat.pow_le_pow_right (by decide) (by omega)
  have leafBound : tree.toNat % 2^hp < 2^32 :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le width
  dsimp only
  rw [amount, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_and, mask,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt leafBound]

/-- A reservation for the full depth is sufficient for each push and
its signed allocation-size arithmetic on either machine word width. -/
theorem layer_producer_capacity (depth stride j : Nat) (validDepth : depth ≤ 22)
    (validStride : stride ≤ 40) (inside : j < depth) :
    j ≠ depth ∧ j+1 ≤ depth ∧ j*stride+stride ≤ depth*stride ∧ depth*stride < 2^31 := by
  have next : j+1 ≤ depth := Nat.succ_le_of_lt inside
  have ends := Nat.mul_le_mul_right stride next
  have capacity := Nat.mul_le_mul validDepth validStride
  rw [Nat.succ_mul] at ends
  exact ⟨Nat.ne_of_lt inside,next,ends,by omega⟩

/-- The optimized sibling expression uses masked shift counts and adds
a shifted negative one. Its unsigned result still selects the FIPS row
in the level-contiguous tree. -/
theorem cached_auth_machine_index (bits hp h : Nat) (leaf : BitVec 32)
    (machine : bits = 32 ∨ bits = 64) (levels : hp ≤ 9)
    (live : h < hp) (valid : leaf.toNat < 2^hp) :
    let relevant := ((leaf >>> (h &&& 31)) ^^^ (1 : BitVec 32)).toNat
    let row := (((-(1 : BitVec bits)) <<< ((hp+1-h) &&& (bits-1))) +
      ((1 : BitVec bits) <<< ((hp+1) &&& (bits-1))) + BitVec.ofNat bits relevant).toNat
    row = slhdsa.cache.pathIndex hp leaf.toNat h ∧ row < 2^(hp+1)-1 := by
  have masked (v : Nat) (small : v ≤ 10) : v &&& (bits-1) = v := by
    rcases machine with rfl | rfl
    · change v &&& (2^5-1) = v
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    · change v &&& (2^6-1) = v
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have maskedHeight : h &&& 31 = h := by
    change h &&& (2^5-1) = h
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have positive : 0 < bits := by omega
  have upper : 2^(hp+1) < 2^bits :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : hp+1 ≤ 10)).trans_lt
      (by rcases machine with rfl | rfl <;> decide)
  have one : (1 : BitVec bits).toNat = 1 := BitVec.toNat_one positive
  have one32 : (1 : BitVec 32).toNat = 1 := by decide
  have power (k : Nat) (bound : k ≤ hp+1) : ((1 : BitVec bits) <<< k).toNat = 2^k := by
    rw [BitVec.toNat_shiftLeft, one, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt ((Nat.pow_le_pow_right (by decide) bound).trans_lt upper)
  have powers : (1 : BitVec bits) <<< (hp+1-h) ≤ (1 : BitVec bits) <<< (hp+1) := by
    rw [BitVec.le_def, power _ (by omega), power _ le_rfl]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rowBound := slhdsa.cache.pathIndex_lt valid live
  have sibling : (leaf.toNat >>> h) ^^^ 1 < 2^bits := by
    unfold slhdsa.cache.pathIndex at rowBound
    omega
  dsimp only
  rw [masked _ (by omega), masked _ (by omega), maskedHeight, BitVec.toNat_xor,
    BitVec.toNat_ushiftRight, one32, BitVec.shiftLeft_neg,
    BitVec.add_comm (-((1 : BitVec bits) <<< (hp+1-h))), BitVec.add_neg_eq_sub,
    BitVec.toNat_add, BitVec.toNat_sub_of_le powers, power _ le_rfl, power _ (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt sibling]
  change slhdsa.cache.pathIndex hp leaf.toNat h % 2^bits = slhdsa.cache.pathIndex hp leaf.toNat h ∧
    slhdsa.cache.pathIndex hp leaf.toNat h % 2^bits < 2^(hp+1)-1
  have noWrap : slhdsa.cache.pathIndex hp leaf.toNat h < 2^bits := by omega
  simpa only [Nat.mod_eq_of_lt noWrap, true_and] using
    (⟨rfl,rowBound⟩ : slhdsa.cache.pathIndex hp leaf.toNat h = slhdsa.cache.pathIndex hp leaf.toNat h ∧
      slhdsa.cache.pathIndex hp leaf.toNat h < 2^(hp+1)-1)

private def digestByte (t : BitVec 64) (b : BitVec 8) : BitVec 64 :=
  (t <<< 8) ||| b.setWidth 64

/-- The decoder's byte fold implements Algorithm 2 and fits in one word
for either digest index slice. -/
theorem digest_byte_fold (input : Spec.Bytes) (bounded : input.length ≤ 8) :
    let total := input.foldl digestByte 0
    total.toNat = Spec.toInt input ∧ total.toNat < 2^(8*input.length) := by
  induction input using List.reverseRecOn with
  | nil => simp [Spec.toInt]
  | append_singleton before byte ih =>
    have short : before.length ≤ 7 := by
      simp only [List.length_append, List.length_singleton] at bounded
      omega
    obtain ⟨eq,bound⟩ := ih (by omega)
    have exponent : 2^(8*before.length) ≤ 2^56 := Nat.pow_le_pow_right (by decide) (by omega)
    have step := slhdsa.shl8_or_eq (before.foldl digestByte 0) byte (bound.trans_le exponent)
    have next : 2^(8*(before.length+1)) = 256*2^(8*before.length) := by
      rw [Nat.mul_add, Nat.pow_add]
      omega
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, digestByte, List.length_append,
      List.length_singleton, slhdsa.toInt_snoc, next] at ⊢
    change (digestByte (before.foldl digestByte 0) byte).toNat = _ ∧
      (digestByte (before.foldl digestByte 0) byte).toNat < _
    change (digestByte (before.foldl digestByte 0) byte).toNat = _ at step
    have byteBound := byte.isLt
    rw [step, ← eq]
    exact ⟨rfl,by omega⟩

/-- Each two-byte group in the unrolled decoder is two scalar steps. -/
theorem digest_two_bytes (total : BitVec 64) (a b : BitVec 8) :
    (total <<< 16 ||| (a.setWidth 64 <<< 8)) ||| b.setWidth 64 =
      digestByte (digestByte total a) b := by
  unfold digestByte
  rw [BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add]

/-- The emitted 32-bit negation and low-six-bit count implement the
tree reduction for the full range of supported tree widths. -/
theorem digest_tree_mask (value : BitVec 64) (bits : Nat) (positive : 0 < bits) (bounded : bits ≤ 64) :
    let shift := (((0 : BitVec 32) - BitVec.ofNat 32 bits) &&& (63 : BitVec 32)).toNat
    let mask := (-1 : BitVec 64) >>> shift
    (value &&& mask).toNat = value.toNat % 2^bits := by
  have mask : ((-1 : BitVec 64) >>>
      (((0 : BitVec 32) - BitVec.ofNat 32 bits) &&& (63 : BitVec 32)).toNat).toNat = 2^bits-1 := by
    interval_cases bits <;> decide
  dsimp only
  rw [BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod]

/-- The penultimate tree uses the top `height` bits of the masked digest
tree word. The other bits of the native argument are zero. -/
theorem penultimate_digest_bits (word skip height : Nat) :
    let index := (word % 2^(skip+height)) >>> skip
    index < 2^height ∧
      ∀ i, index.testBit i = (decide (i < height) && word.testBit (skip+i)) := by
  dsimp only
  constructor
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    rw [← Nat.pow_add, Nat.add_comm height skip]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro i
    rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases selected : i < height
    · have offset : skip+i < skip+height := by omega
      simp [selected, offset]
    · have offset : ¬ skip+i < skip+height := by omega
      simp [selected, offset]

/-- The i686 scan compares both halves of the resident tree index. -/
theorem penultimate_row_equal (lo hi keyLo keyHi : BitVec 32) :
    (lo ^^^ keyLo) ||| (hi ^^^ keyHi) = 0 ↔ lo = keyLo ∧ hi = keyHi := by
  bv_decide

/-- Advancing a failed probe updates the row cursor by one stride. The
remaining count reaches zero exactly at the end of the vector. -/
theorem penultimate_scan_step (base stride keyOffset position count : Nat)
    (live : position < count) (field : keyOffset + 8 ≤ stride) :
    let cursor := base + position*stride + keyOffset
    cursor + 8 ≤ base + count*stride ∧
      cursor + stride = base + (position+1)*stride + keyOffset ∧
      (count-position-1 = 0 ↔ position+1 = count) := by
  dsimp only
  have step : (position+1)*stride = position*stride + stride := by rw [Nat.add_mul, Nat.one_mul]
  have bound : (position+1)*stride ≤ count*stride := Nat.mul_le_mul_right _ (by omega)
  rw [step] at bound ⊢
  omega

/-- Removing an in-range row shifts exactly the tail and leaves one free
row. Inserting at the front moves the initialized prefix into that space. -/
theorem penultimate_move_ranges (position count stride : Nat) (inside : position < count) :
    let tail := (count-position-1)*stride
    (position+1)*stride + tail = count*stride ∧
      position*stride + tail = (count-1)*stride ∧
      stride + (count-1)*stride = count*stride := by
  dsimp only
  have source : position+1+(count-position-1) = count := by omega
  have destination : position+(count-position-1) = count-1 := by omega
  have room : 1+(count-1) = count := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.add_mul, source]
  · rw [← Nat.add_mul, destination]
  · calc
      stride + (count-1)*stride = (1+(count-1))*stride := by simp [Nat.add_mul]
      _ = count*stride := by rw [room]

/-- A bounded context fits the domain byte exactly, and the segmented
digest absorbs that header, context and message as the FIPS frame. -/
theorem pure_digest_frame {bits : Nat} (length : BitVec bits) (ctx msg : Spec.Bytes)
    (same : length.toNat = ctx.length) (fits : ctx.length ≤ 255) :
    (length.setWidth 8).toNat = ctx.length ∧
      ([0, length.setWidth 8] ++ ctx ++ msg) = Spec.withContext msg ctx := by
  have byte : length.setWidth 8 = BitVec.ofNat 8 ctx.length := by
    apply BitVec.eq_of_toNat_eq
    simp [same]
  refine ⟨?_,?_⟩
  · rw [byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp [byte, Spec.withContext, Spec.toByte]

/-- The initial reservation suffices for the two header bytes and both input
slices on the short SHA-2 path, including on a 32-bit target. -/
theorem short_pure_frame_capacity (ctx msg : Nat) (context : ctx ≤ 255) (short : msg < 1024) :
    let capacity := 2 + msg + ctx
    2 ≤ capacity ∧ ctx ≤ capacity - 2 ∧
      msg ≤ capacity - (2 + ctx) ∧ 2 + ctx + msg = capacity ∧ capacity < 2^31 := by
  dsimp
  omega

private def squeezeSegments (parts : List Spec.Bytes) (size : Nat) : Spec.Bytes :=
  let view := parts.foldl (fun state part => part.foldl Spec.Keccak.feed state) Spec.Keccak.initial
  Spec.Keccak.squeeze (Spec.Keccak.finalize view) 0 size

private theorem segment_feed (parts : List Spec.Bytes) (state : Spec.Keccak.State × Nat) :
    parts.foldl (fun s part => part.foldl Spec.Keccak.feed s) state =
      parts.flatten.foldl Spec.Keccak.feed state := by
  induction parts generalizing state with
  | nil => rfl
  | cons part rest ih => simp only [List.foldl_cons, List.flatten_cons, List.foldl_append, ih]

/-- The two native Sponge transcripts share the PRF squeeze as the first
input to H_msg. An unframed message uses one segment, and a pure message
uses the domain bytes, context, and message as three segments. -/
theorem scalar_shake_digest_segments (p : Spec.Params) (family : p.family = .shake)
    (key random seed root : Spec.Bytes) (segments : List Spec.Bytes) :
    let r := squeezeSegments ([key, random] ++ segments) p.n
    let digest := squeezeSegments ([r, seed, root] ++ segments) p.m
    r = Spec.PRFmsg p key random segments.flatten ∧
      digest = Spec.Hmsg p (Spec.PRFmsg p key random segments.flatten) seed root segments.flatten := by
  dsimp only [squeezeSegments]
  simp only [segment_feed, List.cons_append, List.nil_append, List.flatten_cons, Spec.PRFmsg,
    Spec.Hmsg, family, Spec.shake256, List.append_assoc, and_self]

/-- The cache-hit copy uses the byte address of the last row. Both that
row and its one-past-end pointer lie within the representable range. -/
theorem cached_root_address (base count n limit : Nat) (nonempty : 0 < count)
    (positive : 0 < n) (live : base+count*n < limit) :
    base+count*n-n = base+(count-1)*n ∧
      base+(count-1)*n < base+count*n ∧
      base+(count-1)*n+n < limit := by
  have width : count*n = (count-1)*n+n := calc
    count*n = ((count-1)+1)*n := by congr 1; omega
    _ = (count-1)*n+n := Nat.succ_mul _ _
  omega

end CacheopsRust.cache.parallelSign
