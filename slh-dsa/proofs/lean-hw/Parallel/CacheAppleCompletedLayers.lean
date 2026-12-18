import Parallel.CacheAppleLayerRecords
import Parallel.Fused

open Aeneas Aeneas.Std
namespace CacheopsRust.cache.parallelSign.AppleAllocator
open CachePoolHeap CachePoolHeap.Replay CachePoolHeap.Replay.MachineFill
open ParallelCached ParallelCached.Tickets slhdsa slhdsa.ParallelCachedRead
open slhdsa.cache.endtoend

def layerWotsBytes (p : Spec.Params) (root sk pk : Spec.Bytes) (tree leaf j : Nat) :=
  let pos := ParallelSigning.loc p.hp tree leaf j
  Spec.wotsSign p (ParallelFused.message p root sk pk tree leaf j) sk pk
    {(ParallelSigning.addr j pos.1).setTypeAndClear Spec.WOTS_HASH with keypair := pos.2}

/-- A successful layer obtains its authentication rows from its physical
    worker array or from the live cache tree for its address. -/
def observedAuth (p : Spec.Params) (sk pk : Spec.Bytes) (tree leaf active j : Nat)
    (out : PhysicalReturn N) (rows : List Spec.Bytes) : Prop :=
  if j<active then nativeAuth out active p.hp j=some rows else
    let pos := ParallelSigning.loc p.hp tree leaf j
    ∃ nodes, SpecTreeOk p sk pk (ParallelSigning.addr j pos.1) nodes ∧
      ∃ view : TreeView p.n nodes, cachedWalk view p.hp (BitVec.ofNat 32 pos.2)=some rows

theorem observed_layer {computed : Result (TypedPlan N)} (p : Spec.Params) (valid : p.Valid)
    (md sk pk : Spec.Bytes) (a : Spec.Adrs) (tree leaf : Nat) (bounded : leaf<2^p.hp)
    (hit : Option (List Spec.Bytes))
    (raw : Execution computed pool limit (activeLayers p hit*p.hp) (p.k*(1+p.a)))
    (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max)
    (plan : List (List Nat)) (cover : plan.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    (packed : raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,desired p md sk pk a tree leaf hit i)))
    (apple : raw.allocations.bits=64) (width : 0<N.val)
    (j : Nat) (msg : Spec.Bytes) (rows : List Spec.Bytes)
    (observed : observedAuth p sk pk tree leaf (activeLayers p hit) j raw.out rows) :
    let pos := ParallelSigning.loc p.hp tree leaf j
    let adrs := ParallelSigning.addr j pos.1
    let wots := Spec.wotsSign p msg sk pk {adrs.setTypeAndClear Spec.WOTS_HASH with keypair := pos.2}
    ∀ {before after : SignatureBuffer} {prior : Spec.Bytes}, before.contains prior → Appends before (wots :: rows) after →
      after.contains (prior++Spec.xmssSign p msg sk pos.2 pk adrs) := by
  intro pos adrs wots before after prior stored appended
  by_cases active : j<activeLayers p hit
  · simp only [observedAuth,ite_eq_left active] at observed
    obtain ⟨rs,path,output⟩ := execution_xmss_layer p md sk pk a tree leaf hit raw run steps room plan
      cover packed apple width valid j active msg
    have sameRows := Option.some.inj (path.symm.trans observed)
    subst rs
    exact output stored appended
  · simp only [observedAuth,ite_eq_right active] at observed
    obtain ⟨nodes,good,view,path⟩ := observed
    have small : pos.2<2^p.hp := by
      cases j with
      | zero => exact bounded
      | succ j => exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have bits : pos.2<2^32 := small.trans_le (Nat.pow_le_pow_right (by decide) (by have := valid.hp_le; omega))
    have val : (BitVec.ofNat 32 pos.2).toNat=pos.2 := Nat.mod_eq_of_lt bits
    obtain ⟨rs,walk,output⟩ := cached_xmss_layer p valid sk pk msg (ParallelSigning.addr j pos.1)
      (BitVec.ofNat 32 pos.2) (by rw [val]; exact small) nodes good view
    have sameRows := Option.some.inj (walk.symm.trans path)
    subst rs
    rw [val] at output
    exact output stored appended

/-- Compose the actual FORS and authentication reads with the successful
    signature buffer commits on every visited layer. The WOTS contracts
    identify the chunk passed to each bulk append. -/
theorem completed_layers {computed : Result (TypedPlan N)} (p : Spec.Params) (valid : p.Valid)
    (r md sk pk : Spec.Bytes) (a : Spec.Adrs) (tree leaf : Nat) (bounded : leaf<2^p.hp)
    (hit : Option (List Spec.Bytes))
    (raw : Execution computed pool limit (activeLayers p hit*p.hp) (p.k*(1+p.a)))
    (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max)
    (plan : List (List Nat)) (cover : plan.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    (packed : raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,desired p md sk pk a tree leaf hit i)))
    (apple : raw.allocations.bits=64) (width : 0<N.val)
    (first : SignatureBuffer) (empty : first.header.length=0) (ready : first.valid)
    (state : Nat → SignatureBuffer) (forest : List Spec.Bytes)
    (readForest : nativeFors raw.out (p.k*(1+p.a))=some forest)
    (prefixSteps : Appends first (r :: forest) (state 0))
    (wots : Nat → Spec.Bytes) (rows : Nat → List Spec.Bytes)
    (readRows : ∀ j<p.d, observedAuth p sk pk tree leaf (activeLayers p hit) j raw.out (rows j))
    (signed : ∀ j<p.d, wots j=layerWotsBytes p (Spec.forsPkFromSig p (Spec.forsSign p md sk pk a) md pk a)
      sk pk tree leaf j)
    (commits : ∀ j<p.d, Appends (state j) (wots j :: rows j) (state (j+1))) :
    (state p.d).contains (r ++ Spec.forsSign p md sk pk a ++
      Spec.htSign p (Spec.forsPkFromSig p (Spec.forsSign p md sk pk a) md pk a) sk pk tree leaf) := by
  let sig := Spec.forsSign p md sk pk a
  let root := Spec.forsPkFromSig p sig md pk a
  let layer := ParallelFused.layer p root sk pk tree leaf
  obtain ⟨actual,read,flat,_⟩ := execution_fors_output p md sk pk a tree leaf hit raw run steps room plan cover packed apple width
  have same := Option.some.inj (read.symm.trans readForest)
  subst actual
  have initial := prefixSteps.from_empty ready empty
  simp only [List.flatten_cons,flat] at initial
  have invariant (n : Nat) (within : n≤p.d) :
      (state n).contains ((r++sig)++(List.range n).flatMap layer) := by
    induction n with
    | zero => simpa [sig] using initial
    | succ j ih =>
      have live : j<p.d := by omega
      have prior := ih (by omega)
      have observed := readRows j live
      have appended := commits j live
      rw [signed j live] at appended
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,←List.append_assoc]
      let pos := ParallelSigning.loc p.hp tree leaf j
      let msg := ParallelFused.message p root sk pk tree leaf j
      exact observed_layer p valid md sk pk a tree leaf bounded hit raw run steps room plan cover packed apple width
        j msg (rows j) observed prior appended
  have all := invariant p.d (Nat.le_refl _)
  rw [← ParallelFused.hypertree p valid root sk pk tree leaf bounded]
  exact all

/-- On a continuing active layer the recovery primitive consumes the actual
    appended slice. On a penultimate hit the caller copies the cache's last node. -/
def RootHandoff (p : Spec.Params) (sk pk : Spec.Bytes) (tree leaf active j : Nat)
    (signature message next : Spec.Bytes)
    (recover : Nat → Spec.Bytes → Spec.Bytes → Spec.Bytes → Spec.Adrs → Spec.Bytes → Prop :=
      fun idx sig msg seed a result => result=Spec.xmssPkFromSig p idx sig msg seed a) : Prop :=
  let pos := ParallelSigning.loc p.hp tree leaf j
  let addr := ParallelSigning.addr j pos.1
  if j<active then recover pos.2 signature message pk addr next else
    ∃ nodes, SpecTreeOk p sk pk addr nodes ∧ ∃ view : TreeView p.n nodes,
      let width := BitVec.ofNat 64 p.n
      let last := BitVec.ofNat 64 view.base+BitVec.ofNat 64 nodes.length*width-width
      next=(List.range p.n).map (fun k => view.memory ((last+BitVec.ofNat 64 k).toNat))

/-- Derive the message signed at every layer from the preceding physical
    read or recovery call. WOTS correctness is needed only on the observed input. -/
theorem chained_layers {computed : Result (TypedPlan N)} (p : Spec.Params) (valid : p.Valid)
    (r md sk pk : Spec.Bytes) (a : Spec.Adrs) (tree leaf : Nat) (bounded : leaf<2^p.hp)
    (hit : Option (List Spec.Bytes))
    (raw : Execution computed pool limit (activeLayers p hit*p.hp) (p.k*(1+p.a)))
    (run : Writes N → Worker N) (steps : EachInstruction raw.jobs run)
    (room : raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max)
    (plan : List (List Nat)) (cover : plan.flatten.Perm (List.range (activeLayers p hit*p.hp+p.k*(1+p.a))))
    (packed : raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,desired p md sk pk a tree leaf hit i)))
    (apple : raw.allocations.bits=64) (width : 0<N.val)
    (first : SignatureBuffer) (empty : first.header.length=0) (ready : first.valid)
    (state : Nat → SignatureBuffer) (forest : List Spec.Bytes)
    (readForest : nativeFors raw.out (p.k*(1+p.a))=some forest)
    (prefixSteps : Appends first (r :: forest) (state 0))
    (wots : Nat → Spec.Bytes) (rows : Nat → List Spec.Bytes)
    (readRows : ∀ j<p.d, observedAuth p sk pk tree leaf (activeLayers p hit) j raw.out (rows j))
    (messages : Nat → Spec.Bytes)
    (initialMessage : messages 0=Spec.forsPkFromSig p (Spec.forsSign p md sk pk a) md pk a)
    (signed : ∀ j<p.d, let pos := ParallelSigning.loc p.hp tree leaf j
      wots j=Spec.wotsSign p (messages j) sk pk
        {(ParallelSigning.addr j pos.1).setTypeAndClear Spec.WOTS_HASH with keypair := pos.2})
    (commits : ∀ j<p.d, Appends (state j) (wots j :: rows j) (state (j+1)))
    (handoff : ∀ j, j+1<p.d → RootHandoff p sk pk tree leaf (activeLayers p hit) j
      ((state (j+1)).suffix (state j).header.length) (messages j) (messages (j+1))) :
    (state p.d).contains (r ++ Spec.forsSign p md sk pk a ++
      Spec.htSign p (Spec.forsPkFromSig p (Spec.forsSign p md sk pk a) md pk a) sk pk tree leaf) := by
  let sig := Spec.forsSign p md sk pk a
  let root := Spec.forsPkFromSig p sig md pk a
  let layer := ParallelFused.layer p root sk pk tree leaf
  obtain ⟨actual,read,flat,_⟩ := execution_fors_output p md sk pk a tree leaf hit raw run steps room plan cover packed apple width
  have same := Option.some.inj (read.symm.trans readForest)
  subst actual
  have base := prefixSteps.from_empty ready empty
  simp only [List.flatten_cons,flat] at base
  have inv (n : Nat) (within : n≤p.d) :
      (state n).contains ((r++sig)++(List.range n).flatMap layer) ∧
        (n<p.d → messages n=ParallelFused.message p root sk pk tree leaf n) := by
    induction n with
    | zero => exact ⟨by simpa [sig] using base,fun _ => initialMessage⟩
    | succ j ih =>
      have live : j<p.d := by omega
      obtain ⟨prior,msg⟩ := ih (by omega)
      have current := msg live
      let pos := ParallelSigning.loc p.hp tree leaf j
      let addr := ParallelSigning.addr j pos.1
      have committed := commits j live
      rw [signed j live] at committed
      have wrote := observed_layer p valid md sk pk a tree leaf bounded hit raw run steps room plan cover packed
        apple width j (messages j) (rows j) (readRows j live) prior committed
      constructor
      · rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,←List.append_assoc]
        simpa only [layer,ParallelFused.layer,current] using wrote
      · intro next
        have h := handoff j next
        change messages (j+1)=Spec.xmssNode p sk 0 p.hp pk addr
        by_cases active : j<activeLayers p hit
        · simp only [RootHandoff,ite_eq_left active] at h
          rw [h,SignatureBuffer.suffix_bytes prior wrote]
          apply Spec.xmss_correct _ valid
          cases j with
          | zero => exact bounded
          | succ j => exact Nat.mod_lt _ (Nat.two_pow_pos _)
        · simp only [RootHandoff,ite_eq_right active] at h
          obtain ⟨nodes,good,view,copied⟩ := h
          exact copied.trans (cached_next_root p valid sk pk addr nodes good view)
  rw [← ParallelFused.hypertree p valid root sk pk tree leaf bounded]
  exact (inv p.d (Nat.le_refl _)).1

/-- Readbacks and primitive outputs observed on the caller side of a joined execution. -/
def CallerBytes (p : Spec.Params) (r root sk pk : Spec.Bytes) (tree leaf : Nat)
    (hit : Option (List Spec.Bytes)) (out : PhysicalReturn N) (expected : Spec.Bytes) : Prop :=
      ∀ (first : SignatureBuffer) (state : Nat → SignatureBuffer) (forest : List Spec.Bytes),
      first.valid → first.header.length=0 → nativeFors out (p.k*(1+p.a))=some forest →
      Appends first (r :: forest) (state 0) →
      ∀ (wots : Nat → Spec.Bytes) (rows : Nat → List Spec.Bytes),
      (∀ j<p.d, observedAuth p sk pk tree leaf (activeLayers p hit) j out (rows j)) →
      (∀ j<p.d, wots j=layerWotsBytes p root sk pk tree leaf j) →
      (∀ j<p.d, Appends (state j) (wots j :: rows j) (state (j+1))) →
      let last := state p.d
      ∀ (result : Nat) (frame : Nat → UInt8) (payload : Nat → BitVec 8),
      WordStored frame result last.header.capacity →
      WordStored frame (result+8) last.header.pointer →
      WordStored frame (result+16) last.header.length →
      (∀ i<last.header.length, payload (last.header.pointer+i)=last.memory (last.header.pointer+i)) →
      (SignatureBuffer.mk (readHeader frame result) payload).readback=expected

/-- The caller's successful return bytes for Algorithm 19, under the
    physical worker, primitive, cache and allocation preservation contracts. -/
theorem returned_signature {N : Usize} {computed : Result (TypedPlan N)} (p : Spec.Params) (valid : p.Valid)
    (message key randomness : Spec.Bytes) (hit : Option (List Spec.Bytes)) :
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
    ∀ (raw : Execution computed pool limit count (p.k*(1+p.a))) (run : Writes N → Worker N),
      EachInstruction raw.jobs run →
      raw.jobs.length+ParallelKeygenHost.participants pool limit<Usize.max →
      ∀ plan : List (List Nat), plan.flatten.Perm (List.range (count+p.k*(1+p.a))) →
      raw.jobs.map (List.map byteEntry)=plan.map (List.map fun i => (i,desired p md sk pk a tree leaf hit i)) →
      raw.allocations.bits=64 → 0<N.val →
      CallerBytes p r root sk pk tree leaf hit raw.out (Spec.slhSignInternal p message key randomness) := by
  intro sk pk r digest md tree leaf a root count raw run steps room plan cover packed apple width
    first state forest ready empty read copied wots rows auth signed commits last result frame payload cap ptr len kept
  have shape : p.h/p.d=p.hp := by rw [valid.h_eq,Nat.mul_div_cancel_left _ (by have := valid.d_ge; omega)]
  have bounded : leaf<2^p.hp := by
    dsimp only [leaf,Spec.digestLeaf]
    rw [shape]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have stored := completed_layers p valid r md sk pk a tree leaf bounded hit raw run steps room
    plan cover packed apple width first empty ready state forest read copied wots rows auth signed commits
  exact (SignatureBuffer.returned_bytes stored result frame payload cap ptr len kept).2.2

end CacheopsRust.cache.parallelSign.AppleAllocator
