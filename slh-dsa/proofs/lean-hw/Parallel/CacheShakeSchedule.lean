import Parallel.CacheShakeWrites
import Parallel.CacheSha2Inputs

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign.shakePlan
open slhdsa ShakeBatch ParallelCached ParallelCachedRead ParallelCached.Tickets
set_option linter.concreteInstances false

theorem xmss_room {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (active : Usize) (depth : active.val≤p.d.val) : active.val*p.hp.val≤Usize.max := by
  have d : p.d.val≤22 := pn.valid.d_le
  have h : p.hp.val≤9 := pn.valid.hp_le
  have bounded := Nat.mul_le_mul (depth.trans d) h
  have max := slhdsa.cache.endtoend.usize_max_ge
  omega

theorem fors_room {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N) :
    p.k.val*(1+p.a.val)≤Usize.max := by
  have k : p.k.val≤35 := pn.valid.k_le
  have a : p.a.val≤14 := pn.valid.a_le
  have bounded := Nat.mul_le_mul k (show 1+p.a.val≤15 by omega)
  have max := slhdsa.cache.endtoend.usize_max_ge
  omega

variable [machine : Machine]

/-- The SHAKE digest planner, typed ticket computations, terminal heap and
post-join assembly produce the FIPS signature with either worker dispatch.
The machine premise covers the packed permutation at the selected width. -/
theorem digest_signature {N : Usize} (simd : Bool) (enabled : 0<(widthFor simd).val)
    (permutes : simd=true → PermutationCorrect)
    (p : params.Params) (pn : PN (toSlhParams p) N) (md : Slice U8)
    (digestSize : md.length=(p.k.val*p.a.val+7)/8)
    (sk seed : Array U8 N) (addr : address.Adrs) (tree : U64) (leaf : U32)
    (leafBound : leaf.val<2^p.hp.val) (r : Array U8 N)
    (top : Nodes N) (hit : Option (Nodes N)) (active : Usize)
    (levels : activeLayers (Shake.params (toSlhParams p))
      (hit.map fun rows => rows.val.map fun row => bytes row.val)=active.val)
    (topOk : cachedTree (Shake.params (toSlhParams p)) (bytes sk.val) (bytes seed.val)
      (p.d.val-1) (ParallelSigning.loc p.hp.val tree.val leaf.val (p.d.val-1)).1 top)
    (hitOk : ∀ t, hit=some t →
      cachedTree (Shake.params (toSlhParams p)) (bytes sk.val) (bytes seed.val)
        (p.d.val-2) (ParallelSigning.loc p.hp.val tree.val leaf.val (p.d.val-2)).1 t) :
    let P := Shake.params (toSlhParams p)
    let pk := bytes seed.val
    let a := adrsS (toSlhAdrs addr)
    let hitBytes := hit.map fun rows => rows.val.map fun row => bytes row.val
    let base := active.val*p.hp.val
    let total := p.k.val*(1+p.a.val)
    let depth : active.val≤p.d.val := levels ▸ Nat.sub_le _ _
    let cut := core.cmp.impls.OrdU32.min p.a 7#u32
    let fors := Spec.forsSign P (bytes md.val) (bytes sk.val) pk a
    let expectedRoot := Spec.forsPkFromSig P fors (bytes md.val) pk a
    (do let layers ← build_layers p tree leaf
        let (digits,_,_,_,cap) ← sha2Plan.inputs p md active
        let jobs ← build p active cap (widthFor simd) cut
        ok (layers,digits,jobs)) ⦃ (layers,digits,jobs) =>
      ∀ sorted : List (U64 × Job), sorted.Perm jobs.val →
        sha2Plan.traces (ticket simd p digits.deref base layers sk seed addr) sorted ⦃ physical =>
          (physical.flatten.map Prod.fst).Perm (List.range (base+total)) ∧
          BoundedQueue physical ∧
          ∀ {workers st}, Reach physical workers st → 0<workers → (¬∃ next, Step physical st next) →
            (do let (sig,root) ← forestRoot (.shake seed) p md addr r
                  (tableView st.cells base total (fors_room p pn))
                hypertree ⟨⟨layers.deref,0⟩,0#usize⟩ p sk (.shake seed) top hit layers
                  (tableView st.cells 0 base (xmss_room p pn active depth)) sig root)
              ⦃ out => bytes out.val=bytes r.val ++ fors ++
                Spec.htSign P expectedRoot (bytes sk.val) pk tree.val leaf.val ⦄ ⦄ ⦄ := by
  intro P pk a hitBytes base total depth cut fors expectedRoot
  have split : cut.val≤p.a.val := by simp [cut,core.cmp.impls.OrdU32.min];split <;> scalar_tac
  step with layer_table p pn.valid.hp_le tree leaf as ⟨layers,table⟩
  obtain ⟨⟨digits,stride,xmss,forsCount,cap⟩,ready,count,decode,_,_,_,_⟩ :=
    spec_imp_exists (sha2Plan.inputs_spec p pn md digestSize active depth)
  rw [ready]
  simp only [bind_ok]
  step with sorted_ownership p pn active cap (widthFor simd) cut depth enabled split as ⟨jobs,entries,ownership⟩
  intro sorted perm
  let value := desired P (bytes md.val) (bytes sk.val) pk a tree.val leaf.val hitBytes
  let slots := queueSlots simd base p.a.val ∘ view
  have decoded (t) (live : t<p.k.val) :
      digits.deref.val[t]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[t]! := by
    simpa [alloc.vec.Vec.deref] using decode t (count.symm ▸ live)
  have selectedCount : digits.deref.length=p.k.val := by
    simpa [alloc.vec.Vec.deref,Slice.length] using count
  apply WP.spec_mono (sha2Plan.traces_spec _ slots value sorted (fun (w,job) live =>
    ticket_writes simd permutes p pn md digits.deref selectedCount decoded sk seed addr tree leaf leafBound
      layers table active cut depth split hitBytes levels w job
      (sorted_ticket p active (widthFor simd) cut enabled entries perm w job live)))
  intro physical packed
  let plan := sorted.map slots
  have geometry : plan.flatten.Perm (List.range (activeLayers P hitBytes*P.hp+P.k*(1+P.a))) := by
    have hP : P.hp=p.hp.val := rfl
    have aP : P.a=p.a.val := rfl
    have kP : P.k=p.k.val := rfl
    rw [levels,hP,aP,kP]
    simpa only [List.flatMap_def,plan,slots,base,Nat.add_comm 1] using ownership sorted perm simd
  obtain ⟨len,slotsCover,indexed⟩ := checked_ledger physical plan value _ packed geometry
  have owns := slotsCover.nodup_iff.mpr List.nodup_range
  have nonempty : ∀ row∈plan, row≠[] := by
    intro row mem
    obtain ⟨⟨w,job⟩,issued,rfl⟩ := List.mem_map.mp mem
    have ticket := sorted_ticket p active (widthFor simd) cut enabled entries perm w job issued
    apply List.length_pos_iff.mp
    have productSize (xs ys : List Nat) : (xs.product ys).length=xs.length*ys.length :=
      List.length_product xs ys
    cases job <;> cases simd <;>
      simp_all [TicketBounds,slots,view,queueSlots,destinations,productSize] <;>
      exact Nat.mul_pos (by omega) (by omega)
  have limit : activeLayers P hitBytes*P.hp+P.k*(1+P.a)≤723 := by
    rw [levels]
    change active.val*p.hp.val+p.k.val*(1+p.a.val)≤723
    simpa only [Nat.add_comm 1] using cached_slot_bound p pn active.val depth
  have baseEq : activeLayers P hitBytes*P.hp=base := by rw [levels];rfl
  have cover : (physical.flatten.map Prod.fst).Perm (List.range (base+total)) := by
    simpa only [baseEq,show P.k=p.k.val from rfl,show P.a=p.a.val from rfl,total] using slotsCover
  refine ⟨cover,checked_queue_bound physical plan value _ packed geometry nonempty limit,?_⟩
  intro workers st reach positive stopped
  have joined := physical_root (.shake seed) trivial p pn md digestSize (bytes sk.val) addr
    tree.val leaf.val hitBytes plan r physical len owns reach positive stopped (fors_room p pn) geometry indexed
  have joined' : forestRoot (.shake seed) p md addr r (tableView st.cells base total (fors_room p pn))
      ⦃ out => bytes out.1.val=bytes r.val++fors ∧ bytes out.2.val=expectedRoot ⦄ := by
    change forestRoot (.shake seed) p md addr r (tableView st.cells (activeLayers P hitBytes*P.hp) total _)
      ⦃ _ ⦄ at joined
    simpa only [baseEq,ForestSeed.param,ForestSeed.public,P,pk,a,fors,expectedRoot] using joined
  apply WP.spec_bind joined'
  rintro ⟨sig,root⟩ ⟨packedSig,recovered⟩
  let cellTable := tableView st.cells 0 base (xmss_room p pn active depth)
  have paths : joinedPaths p P (bytes sk.val) pk tree.val leaf.val (activeLayers P hitBytes) cellTable := by
    intro j live init enough
    have cap : activeLayers P hitBytes*P.hp≤Usize.max := baseEq.symm ▸ xmss_room p pn active depth
    have read := physical_auth P (bytes md.val) (bytes sk.val) pk a tree.val leaf.val hitBytes
      plan physical len owns reach positive stopped geometry indexed cap p.hp rfl j live init enough
    simpa only [show activeLayers P hitBytes*p.hp.val=base from baseEq,
      cellTable,show P.hp=p.hp.val from rfl] using read
  have valid : P.Valid := ⟨pn.valid.n_cases,pn.valid.lgw_eq,pn.valid.d_ge,pn.valid.d_le,pn.valid.hp_pos,
    pn.valid.hp_le,pn.valid.h_eq,pn.valid.tree_le,pn.valid.a_pos,pn.valid.a_le,pn.valid.k_pos,
    pn.valid.k_le,pn.valid.m_eq⟩
  have nEq : P.n=N.val := pn.n
  have n : N.val≤32 := by rcases valid.n_cases with h|h|h <;> omega
  have hp : p.hp.val≤9 := pn.valid.hp_le
  have d : p.d.val≤22 := pn.valid.d_le
  have a' : p.a.val≤14 := pn.valid.a_le
  have k : p.k.val≤35 := pn.valid.k_le
  have fLen : fors.length≤16800 := by
    rw [Spec.forsSign_length P valid]
    change p.k.val*(1+p.a.val)*P.n≤16800
    rw [nEq]
    exact Nat.mul_le_mul (Nat.mul_le_mul k (by omega : 1+p.a.val≤15)) n
  have prefixSize : sig.length=N.val+fors.length := by
    simpa [bytes_length,alloc.vec.Vec.length,r.length_eq] using congrArg List.length packedSig
  have seg : (2*N.val+3+p.hp.val)*N.val≤2432 :=
    Nat.mul_le_mul (show 2*N.val+3+p.hp.val≤76 by omega) n
  have limit := Nat.mul_le_mul d seg
  have max := slhdsa.cache.endtoend.usize_max_ge
  have room : sig.length+p.d.val*((2*N.val+3+p.hp.val)*N.val)≤Usize.max := by omega
  apply WP.spec_mono (hypertree_fips p pn sk (.shake seed) trivial top hit layers cellTable sig root
    tree.val leaf.val table leafBound topOk hitOk paths room)
  intro out signature
  rwa [packedSig,recovered] at signature

end CacheopsRust.cache.parallelSign.shakePlan
