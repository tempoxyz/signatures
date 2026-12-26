import Parallel.CacheSha2Schedule
import Parallel.CacheWorkerGuard
import Parallel.CacheHypertree

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign.sha2Plan
open slhdsa ParallelCached ParallelCachedRead ParallelCached.Tickets

def inputs (p1 : params.Params) (md : Slice U8) (active_layers : Usize) := do
  let i2 ← lift (UScalar.cast .Usize p1.k)
  let fors_indices ← slhdsa.util.base_2b md p1.a i2
  let i3 ← lift (UScalar.cast .Usize p1.a)
  let fors_stride ← i3 + 1#usize
  let i4 ← lift (UScalar.cast .Usize p1.hp)
  let xmss_count ← active_layers * i4
  let i5 ← lift (UScalar.cast .Usize p1.k)
  let fors_total_nodes ← i5 * fors_stride
  let i6 ← lift (UScalar.cast .Usize p1.k)
  let i7 ← i6 * 8#usize
  let i8 ← xmss_count + i7
  ok (fors_indices,fors_stride,xmss_count,fors_total_nodes,i8)

theorem inputs_spec {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N) (md : Slice U8)
    (digestSize : md.length=(p.k.val*p.a.val+7)/8) (active : Usize) (depth : active.val≤p.d.val) :
    inputs p md active ⦃ (digits,stride,xmss,fors,cap) =>
      digits.length=p.k.val ∧ (∀ i<digits.length, digits.val[i]!.val=(Spec.base2b (bytes md.val) p.a.val p.k.val)[i]!) ∧
      stride.val=p.a.val+1 ∧ xmss.val=active.val*p.hp.val ∧ fors.val=p.k.val*(p.a.val+1) ∧
      cap.val=xmss.val+p.k.val*8 ⦄ := by
  have a : p.a.val≤14 := pn.valid.a_le
  have k : p.k.val≤35 := pn.valid.k_le
  have hp : p.hp.val≤9 := pn.valid.hp_le
  have d := depth.trans pn.valid.d_le
  have max := slhdsa.cache.endtoend.usize_max_ge
  have fit (x : U32) (bound : x.val≤35) : (UScalar.cast .Usize x).val=x.val := by
    rw [UScalar.cast_val_eq];apply Nat.mod_eq_of_lt; change x.val<2^System.Platform.numBits; rcases System.Platform.numBits_eq with bits|bits <;> rw [bits] <;> omega
  have xBound := Nat.mul_le_mul d hp
  have fBound := Nat.mul_le_mul k (show p.a.val+1≤15 by omega)
  unfold inputs
  simp only [lift,bind_ok]
  step with base_2b_spec md p.a (UScalar.cast .Usize p.k) ⟨pn.valid.a_pos,by omega⟩
    (by rw [fit _ k,digestSize];omega) as ⟨digits,data,size,_⟩
  step as ⟨stride,strideEq⟩
  step as ⟨xmss,xmssEq⟩
  step as ⟨fors,forsEq⟩
  step as ⟨reserve,reserveEq⟩
  step as ⟨cap,capEq⟩
  all_goals simp only [fit _ k,fit _ (show p.a.val≤35 by omega),fit _ (show p.hp.val≤35 by omega),
    UScalar.ofNatCore_val_eq] at *
  all_goals first | (refine ⟨size,?_,strideEq,xmssEq,?_,?_⟩
                     · intro i live;rw [←data,fors_nats_getElem! _ _ live,getElem!_pos digits.val _ live]
                     · rw [forsEq,strideEq]
                     · rw [capEq,reserveEq]) | (simp_all;scalar_tac)

/-- Typed source preparation and the subsequently joined FORS result from raw
digest bytes, including both allocations' sizes and the exact cutoff. -/
theorem digest_root {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (digestSize : md.length=(p.k.val*p.a.val+7)/8)
    (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (addr : address.Adrs) (tree : U64) (leaf : U32) (leafBound : leaf.val<2^p.hp.val)
    (r : Array U8 N) (hit : Option (List Spec.Bytes)) (active : Usize)
    (levels : activeLayers (paramsS (toSlhParams p)) hit=active.val) :
    let P := paramsS (toSlhParams p)
    let pub := bytes seed.pk_seed.val
    let a := adrsS (toSlhAdrs addr)
    let fors := Spec.forsSign P (bytes md.val) (bytes sk.val) pub a
    (do let layers ← build_layers p tree leaf
        let (digits,stride,xmss,total,cap) ← inputs p md active
        let jobs ← build p active cap stride (core.cmp.impls.OrdU32.min p.a 8#u32) (alloc.vec.Vec.deref digits)
        ok (layers,stride,xmss,total,jobs)) ⦃ (layers,stride,xmss,total,jobs) =>
      LayerTable p.hp.val tree.val leaf.val p.d.val layers ∧
      ∀ sorted : List (U64 × Job), sorted.Perm jobs.val →
        traces (ticket p layers sk seed addr stride xmss.val) sorted ⦃ physical =>
          (physical.flatten.map Prod.fst).Perm (List.range (xmss.val+total.val)) ∧ BoundedQueue physical ∧
          ∀ {workers st}, Reach physical workers st → 0<workers → (¬∃ next, Step physical st next) →
            AuthReads P (bytes sk.val) pub tree.val leaf.val p.hp active.val st.cells ∧
            forestRoot (.sha2 seed) p md addr r (tableView st.cells xmss.val total.val (by scalar_tac))
              ⦃ out => bytes out.1.val=bytes r.val ++ fors ∧ bytes out.2.val=Spec.forsPkFromSig P fors (bytes md.val) pub a ⦄ ⦄ ⦄ := by
  intro P pub a fors
  obtain ⟨layers,built,table⟩ := spec_imp_exists (layer_table p pn.valid.hp_le tree leaf)
  have depth : active.val≤p.d.val := by rw [←levels]; exact Nat.sub_le _ _
  obtain ⟨⟨digits,stride,xmss,total,cap⟩,ready,count,decoded,strideEq,xmssEq,totalEq,_⟩ :=
    spec_imp_exists (inputs_spec p pn md digestSize active depth)
  let cut := core.cmp.impls.OrdU32.min p.a 8#u32
  have split : cut.val≤p.a.val := by simp [cut,core.cmp.impls.OrdU32.min];split <;> scalar_tac
  have assembled := published_root p pn md digestSize sk seed hs addr tree leaf leafBound r hit active cap
    stride cut levels split strideEq (alloc.vec.Vec.deref digits) (by simpa using count) (by simpa using decoded)
  rw [built] at assembled
  simp only [bind_ok] at assembled
  obtain ⟨⟨_,jobs⟩,run,correct⟩ := spec_imp_exists assembled
  rw [built,ready]
  simp only [bind_ok]
  cases result : build p active cap stride cut (alloc.vec.Vec.deref digits) <;>
    simp [result] at run
  obtain ⟨rfl,rfl⟩ := run
  simp only [cut] at result
  change (do let jobs ← build p active cap stride (core.cmp.impls.OrdU32.min p.a 8#u32) digits.deref
             ok (layers,stride,xmss,total,jobs)) ⦃ _ ⦄
  rw [result]
  simp only [bind_ok,WP.spec_ok]
  refine ⟨table,?_⟩
  intro sorted perm
  rw [xmssEq]
  apply WP.spec_mono (correct sorted perm)
  rintro physical ⟨cover,bounded,done⟩
  have size : total.val=p.k.val*(1+p.a.val) := by rw [totalEq,Nat.add_comm 1]
  refine ⟨by simpa only [size] using cover,bounded,?_⟩
  intro workers st reach pos stopped
  obtain ⟨auth,root⟩ := done reach pos stopped
  refine ⟨auth,?_⟩
  simpa only [size] using root (by rw [←size];scalar_tac)

/-- The typed terminal SHA-2 heap supplies both post-join consumers. The
result includes the randomizer, FORS signature and complete hypertree. -/
theorem digest_signature {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (md : Slice U8) (digestSize : md.length=(p.k.val*p.a.val+7)/8)
    (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk (toSlhSeed seed))
    (addr : address.Adrs) (tree : U64) (leaf : U32) (leafBound : leaf.val<2^p.hp.val)
    (r : Array U8 N) (top : Nodes N) (hit : Option (Nodes N)) (active : Usize)
    (levels : activeLayers (paramsS (toSlhParams p))
      (hit.map fun rows => rows.val.map fun row => bytes row.val)=active.val)
    (topOk : cachedTree (paramsS (toSlhParams p)) (bytes sk.val) (bytes seed.pk_seed.val)
      (p.d.val-1) (ParallelSigning.loc p.hp.val tree.val leaf.val (p.d.val-1)).1 top)
    (hitOk : ∀ t, hit=some t →
      cachedTree (paramsS (toSlhParams p)) (bytes sk.val) (bytes seed.pk_seed.val)
        (p.d.val-2) (ParallelSigning.loc p.hp.val tree.val leaf.val (p.d.val-2)).1 t) :
    let P := paramsS (toSlhParams p)
    let pk := bytes seed.pk_seed.val
    let a := adrsS (toSlhAdrs addr)
    let fors := Spec.forsSign P (bytes md.val) (bytes sk.val) pk a
    let expectedRoot := Spec.forsPkFromSig P fors (bytes md.val) pk a
    (do let layers ← build_layers p tree leaf
        let (digits,stride,xmss,total,cap) ← inputs p md active
        let jobs ← build p active cap stride (core.cmp.impls.OrdU32.min p.a 8#u32) digits.deref
        ok (layers,stride,xmss,total,jobs)) ⦃ (layers,stride,xmss,total,jobs) =>
      ∀ sorted : List (U64 × Job), sorted.Perm jobs.val →
        traces (ticket p layers sk seed addr stride xmss.val) sorted ⦃ physical =>
          (physical.flatten.map Prod.fst).Perm (List.range (xmss.val+total.val)) ∧ BoundedQueue physical ∧
          ∀ {workers st}, Reach physical workers st → 0<workers → (¬∃ next, Step physical st next) →
            let xmssRoom : active.val*p.hp.val≤Usize.max := by
              have bound := Nat.mul_le_mul (show active.val≤22 by
                rw [←levels]; exact (Nat.sub_le _ _).trans pn.valid.d_le)
                (show p.hp.val≤9 from pn.valid.hp_le)
              have max := slhdsa.cache.endtoend.usize_max_ge
              omega
            (do let (sig,root) ← forestRoot (.sha2 seed) p md addr r
                  (tableView st.cells xmss.val total.val (by scalar_tac))
                hypertree ⟨⟨layers.deref,0⟩,0#usize⟩ p sk (.sha2 seed) top hit layers
                  (tableView st.cells 0 (active.val*p.hp.val) xmssRoom) sig root)
              ⦃ out => bytes out.val=bytes r.val ++ fors ++
                Spec.htSign P expectedRoot (bytes sk.val) pk tree.val leaf.val ⦄ ⦄ ⦄ := by
  intro P pk a fors expectedRoot
  apply WP.spec_mono (digest_root p pn md digestSize sk seed hs addr tree leaf leafBound r _ active levels)
  rintro ⟨layers,stride,xmss,total,jobs⟩ ⟨table,schedule⟩ sorted perm
  apply WP.spec_mono (schedule sorted perm)
  rintro physical ⟨owns,bounded,finished⟩
  refine ⟨owns,bounded,?_⟩
  intro workers st reach positive stopped
  dsimp only
  obtain ⟨paths,forest⟩ := finished reach positive stopped
  apply WP.spec_bind forest
  rintro ⟨sig,root⟩ ⟨packed,recovered⟩
  have max := slhdsa.cache.endtoend.usize_max_ge
  have nEq : P.n=N.val := pn.n
  have n : N.val≤32 := by
    rcases pn.valid.n_cases with h|h|h <;> change P.n=_ at h <;> omega
  have hp : p.hp.val≤9 := pn.valid.hp_le
  have d : p.d.val≤22 := pn.valid.d_le
  have a' : p.a.val≤14 := pn.valid.a_le
  have k : p.k.val≤35 := pn.valid.k_le
  have fLen : fors.length ≤ 16800 := by
    rw [Spec.forsSign_length P pn.valid]
    change p.k.val*(1+p.a.val)*P.n≤16800
    rw [nEq]
    exact Nat.mul_le_mul (Nat.mul_le_mul k (by omega : 1+p.a.val≤15)) n
  have prefixSize : sig.length = N.val+fors.length := by
    simpa [bytes_length,alloc.vec.Vec.length,r.length_eq] using congrArg List.length packed
  have seg : (2*N.val+3+p.hp.val)*N.val≤2432 :=
    Nat.mul_le_mul (show 2*N.val+3+p.hp.val≤76 by omega) n
  have limit := Nat.mul_le_mul d seg
  have room : sig.length+p.d.val*((2*N.val+3+p.hp.val)*N.val)≤Usize.max := by omega
  have xmssRoom : active.val*p.hp.val≤Usize.max := by
    have bound := Nat.mul_le_mul (show active.val≤22 by
      rw [←levels]; exact (Nat.sub_le _ _).trans d) hp
    omega
  let xmssTable := tableView st.cells 0 (active.val*p.hp.val) xmssRoom
  have reads := Eq.mp (congrArg
    (fun depth => joinedPaths p P (bytes sk.val) pk tree.val leaf.val depth xmssTable)
    levels.symm) (paths xmssRoom)
  apply WP.spec_mono (hypertree_fips p pn sk (.sha2 seed) hs top hit layers xmssTable sig root
    tree.val leaf.val table leafBound topOk hitOk reads room)
  intro out signature
  rwa [packed,recovered] at signature

/-- On the parallel branch the worker count is the query result and the
active layer count is the depth less the precise number of cache hits. -/
theorem cachedGuard_continues {N : Usize} (p : params.Params) (pn : slhdsa.PN (toSlhParams p) N)
    (hit : Option (Slice (Array U8 N))) (w : Usize) (many : ¬w<2#usize) (resume) :
    ∃ active, cachedGuard p hit (ok w) resume=resume p active w ∧
      active.val=ParallelCached.activeLayers (slhdsa.paramsS (toSlhParams p))
        (hit.map fun rows => rows.val.map fun row => slhdsa.bytes row.val) := by
  have hp : p.hp ≠ 0#u32 := by have pos : 0<p.hp.val := pn.valid.hp_pos; intro eq;rw [eq] at pos;contradiction
  have depth : p.d.val≤22 := pn.valid.d_le
  have castEq : (UScalar.cast .Usize p.d).val=p.d.val := by
    rw [UScalar.cast_val_eq];apply Nat.mod_eq_of_lt
    change p.d.val<2^System.Platform.numBits
    rcases System.Platform.numBits_eq with bits|bits <;> rw [bits] <;> omega
  have sub (n : Usize) : (core.num.Usize.saturating_sub (UScalar.cast .Usize p.d) n).val=p.d.val-n.val := by
    change (0 ⊔ ((UScalar.cast .Usize p.d).val-n.val)) % 2^System.Platform.numBits=_
    rw [castEq,Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with bits|bits <;> rw [bits] <;> omega
  have live : ¬w.val≤1 := by change ¬w.val<2 at many;omega
  cases hit <;> by_cases d : p.d≥2#u32 <;>
    simp [cachedGuard,core.option.Option.is_some,d,live,hp,lift,ParallelCached.activeLayers] <;>
    exact ⟨_,rfl,by simp [sub] <;> split <;> scalar_tac⟩

end CacheopsRust.cache.parallelSign.sha2Plan
