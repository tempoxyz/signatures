import Parallel.CacheLayerWots
import Parallel.CacheLayerTable

open Aeneas Aeneas.Std Result ControlFlow
namespace CacheopsRust.cache.parallelSign
open slhdsa ParallelCachedRead ParallelSigning slhdsa.cache.endtoend

private abbrev LayerIter := core.iter.adapters.enumerate.Enumerate
  (core.slice.iter.Iter (address.Adrs × U32))

private abbrev LayerState (N : Usize) :=
  LayerIter × Option (Slice (Array U8 N)) × alloc.vec.Vec U8 × Array U8 N

/-- The extracted post-join loop with checked models of the owned WOTS
extension, OnceLock reads and XMSS recovery range. -/
@[rust_loop_body]
def hypertree.body {N : Usize} (p : params.Params) (sk : Array U8 N) (seed : ForestSeed N)
    (top_tree : Slice (Array U8 N)) (layers : Layers)
    (xmss_slots : alloc.vec.Vec (Option (Array U8 N))) (iter : LayerIter)
    (layer_d2_hit : Option (Slice (Array U8 N))) (sig : alloc.vec.Vec U8) (root : Array U8 N) :
    Result (ControlFlow (LayerState N) (alloc.vec.Vec U8)) := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter (address.Adrs × U32)) iter
  match o with
  | none => ok (done sig)
  | some (j, (addr, index)) =>
    let start := alloc.vec.Vec.len sig
    let sig1 ← layerWots seed sig root sk addr index
    let i8 ← lift (UScalar.cast .Usize p.d)
    let i9 ← i8 - 1#usize
    if j = i9 then
      let sig2 ← CacheopsRust.cache.append_auth_path top_tree p.hp index sig1
      ok (cont (iter1, layer_d2_hit, sig2, root))
    else
      let i10 ← j + 2#usize
      let i11 ← lift (UScalar.cast .Usize p.d)
      if i10 = i11 then
        match layer_d2_hit with
        | none =>
          let sig2 ← ParallelCachedAuthRead.copy { start := 0#u32, «end» := p.hp } p.hp xmss_slots sig1 j
          let root1 ← recoverLayer seed p index sig2 start root addr
          ok (cont (iter1, none, sig2, root1))
        | some d2_tree =>
          let sig2 ← CacheopsRust.cache.append_auth_path d2_tree p.hp index sig1
          let root1 ← CacheopsRust.cache.tree_root d2_tree
          ok (cont (iter1, layer_d2_hit, sig2, root1))
      else
        let sig2 ← ParallelCachedAuthRead.copy { start := 0#u32, «end» := p.hp } p.hp xmss_slots sig1 j
        let i12 ← j + 1#usize
        let i13 := alloc.vec.Vec.len layers
        if i12 < i13 then
          let root1 ← recoverLayer seed p index sig2 start root addr
          ok (cont (iter1, layer_d2_hit, sig2, root1))
        else ok (cont (iter1, layer_d2_hit, sig2, root))

@[rust_loop]
def hypertree {N : Usize} (iter : LayerIter) (p : params.Params) (sk : Array U8 N)
    (seed : ForestSeed N) (top_tree : Slice (Array U8 N))
    (layer_d2_hit : Option (Slice (Array U8 N))) (layers : Layers)
    (xmss_slots : alloc.vec.Vec (Option (Array U8 N))) (sig : alloc.vec.Vec U8) (root : Array U8 N) :
    Result (alloc.vec.Vec U8) :=
  loop (fun (iter1, layer_d2_hit1, sig1, root1) =>
    hypertree.body p sk seed top_tree layers xmss_slots iter1 layer_d2_hit1 sig1 root1)
    (iter, layer_d2_hit, sig, root)

abbrev Nodes (N : Usize) := Slice (Array U8 N)

def cachedTree {N : Usize} (P : Spec.Params) (sk pk : Spec.Bytes)
    (j t : Nat) (tree : Nodes N) : Prop :=
  tree.length = treeSize P.hp ∧ slhdsa.cache.Built tree P sk pk (layerAdrs j t)

def joinedPaths {N : Usize} (p : params.Params) (P : Spec.Params) (sk pk : Spec.Bytes)
    (tree leaf depth : Nat) (cells : alloc.vec.Vec (Option (Array U8 N))) : Prop :=
  ∀ (j : Usize), j.val < depth → ∀ init : alloc.vec.Vec U8,
    init.length + p.hp.val*N.val ≤ Usize.max →
    ParallelCachedAuthRead.copy ⟨0#u32,p.hp⟩ p.hp cells init j
      ⦃ out => bytes out.val = bytes init.val ++ (List.range p.hp.val).flatMap
        (fun h => ParallelCached.xmssValue P sk pk tree leaf (j.val*p.hp.val+h)) ⦄

private theorem seed_valid {N : Usize} (s : ForestSeed N) (p : params.Params)
    (pn : PN (toSlhParams p) N) : (s.param p).Valid := by
  cases s <;> exact ⟨pn.valid.n_cases,pn.valid.lgw_eq,pn.valid.d_ge,pn.valid.d_le,pn.valid.hp_pos,
    pn.valid.hp_le,pn.valid.h_eq,pn.valid.tree_le,pn.valid.a_pos,pn.valid.a_le,pn.valid.k_pos,
    pn.valid.k_le,pn.valid.m_eq⟩

private theorem seed_dims {N : Usize} (s : ForestSeed N) (p : params.Params) :
    (s.param p).hp = p.hp.val ∧ (s.param p).d = p.d.val := by cases s <;> exact ⟨rfl,rfl⟩

private theorem seed_segment {N : Usize} (s : ForestSeed N) (p : params.Params)
    (pn : PN (toSlhParams p) N) :
    (s.param p).xmssSigBytes = (2*N.val+3+p.hp.val)*N.val := by
  have width : (s.param p).n=N.val := by cases s <;> exact pn.n
  have valid := seed_valid s p pn
  have wl : (s.param p).len = 2*N.val+3 := by
    rcases valid.n_cases with n|n|n <;>
      simp [Spec.Params.len,Spec.Params.len1,Spec.Params.len2,Spec.Params.w,valid.lgw_eq,n,←width]
  rw [Spec.Params.xmssSigBytes, wl, width, (seed_dims s p).1]

private theorem position_fold (P : Spec.Params) (sk pk root : Spec.Bytes) (tree leaf : Nat) (j : Nat) :
    ((List.range j).foldl (Spec.htLayer P sk pk) ([],root,tree,leaf)).2.2 = loc P.hp tree leaf j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [Spec.htLayer,loc]
    rw [congrArg Prod.fst ih]

theorem loc_tree (hp tree leaf j : Nat) :
    (loc hp tree leaf j).1 = tree >>> (hp*j) := by
  induction j with
  | zero => simp [loc]
  | succ j ih => simp [loc,ih,Nat.mul_succ,Nat.shiftRight_add]

private theorem loc_leaf (hp tree leaf j : Nat) (bound : leaf < 2^hp) :
    (loc hp tree leaf j).2 < 2^hp := by
  cases j with
  | zero => exact bound
  | succ j => exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem loc_auth (P : Spec.Params) (valid : P.Valid) (sk pk : Spec.Bytes)
    (tree leaf j h : Nat) (live : h<P.hp) :
    ParallelCached.xmssValue P sk pk tree leaf (j*P.hp+h) =
      Spec.xmssNode P sk (((loc P.hp tree leaf j).2 / 2^h) ^^^ 1) h pk
        (layerAdrs j (loc P.hp tree leaf j).1) := by
  have div : (j*P.hp+h)/P.hp=j := by
    rw [Nat.mul_comm j P.hp,Nat.mul_add_div valid.hp_pos,Nat.div_eq_of_lt live,Nat.add_zero]
  have mod : (j*P.hp+h)%P.hp=h := by simp [Nat.add_mod,Nat.mod_eq_of_lt live]
  simp only [ParallelCached.xmssValue,div,mod]

private theorem cast_depth (p : params.Params) (h : p.d.val ≤ 22) :
    (UScalar.cast .Usize p.d).val = p.d.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  change p.d.val<2^System.Platform.numBits
  rcases System.Platform.numBits_eq with bits|bits <;> rw [bits] <;> omega

private theorem hypertree_step {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk : Array U8 N) (seed : ForestSeed N) (validSeed : seed.valid)
    (top : Nodes N) (hit : Option (Nodes N)) (layers : Layers)
    (cells : alloc.vec.Vec (Option (Array U8 N))) (it next : LayerIter)
    (sig : alloc.vec.Vec U8) (root : Array U8 N) (j : Usize) (a : address.Adrs) (index : U32)
    (tree leaf : Nat)
    (takeRow : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter (address.Adrs × U32)) it = ok (some (j,(a,index)),next))
    (count : layers.length=p.d.val) (live : j.val<p.d.val)
    (atRow : (adrsS (toSlhAdrs a),index.val) =
      (addr j.val (loc p.hp.val tree leaf j.val).1,(loc p.hp.val tree leaf j.val).2))
    (leafBound : leaf<2^p.hp.val)
    (topOk : j.val=p.d.val-1 →
      cachedTree (seed.param p) (bytes sk.val) (bytes seed.public.val) j.val (loc p.hp.val tree leaf j.val).1 top)
    (hitOk : ∀ d2, hit=some d2 → j.val+2=p.d.val →
      cachedTree (seed.param p) (bytes sk.val) (bytes seed.public.val) j.val (loc p.hp.val tree leaf j.val).1 d2)
    (readOk : joinedPaths p (seed.param p) (bytes sk.val) (bytes seed.public.val) tree leaf
      (ParallelCached.activeLayers (seed.param p) (hit.map fun rows => rows.val.map fun row => bytes row.val)) cells)
    (room : sig.length+(2*N.val+3+p.hp.val)*N.val≤Usize.max) :
    let P := seed.param p
    let pub := bytes seed.public.val
    let a' := adrsS (toSlhAdrs a)
    let part := Spec.xmssSign P (bytes root.val) (bytes sk.val) index.val pub a'
    hypertree.body p sk seed top layers cells it hit sig root ⦃ out =>
      match out with
      | done _ => False
      | cont (it',hit',sig',root') => it'=next ∧ hit'=hit ∧ bytes sig'.val=bytes sig.val++part ∧
          sig'.length=sig.length+(2*N.val+3+p.hp.val)*N.val ∧
          (j.val+1<p.d.val → bytes root'.val=Spec.xmssPkFromSig P index.val part (bytes root.val) pub a') ⦄ := by
  intro P pub a' part
  have valid : P.Valid := seed_valid seed p pn
  have ht : P.hp=p.hp.val := (seed_dims seed p).1
  have depth : P.d=p.d.val := (seed_dims seed p).2
  have addressEq : a'=layerAdrs j.val (loc p.hp.val tree leaf j.val).1 := congrArg Prod.fst atRow
  have leafEq : index.val=(loc p.hp.val tree leaf j.val).2 := congrArg Prod.snd atRow
  have idx : index.val < 2^p.hp.val := by rw [leafEq];exact loc_leaf p.hp.val tree leaf j.val leafBound
  have segment : part.length=(2*N.val+3+p.hp.val)*N.val := (Spec.xmssSign_length P valid (bytes root.val) (bytes sk.val) index.val pub a').trans
    (seed_segment seed p pn)
  have cast := cast_depth p pn.valid.d_le
  have d2 := pn.valid.d_ge
  have d22 := pn.valid.d_le
  have splitBytes : N.val*(2*N.val+3)+p.hp.val*N.val=(2*N.val+3+p.hp.val)*N.val := by ring
  have wotsRoom : sig.length+N.val*(2*N.val+3)≤Usize.max := by omega
  unfold hypertree.body
  rw [takeRow]
  simp only [bind_ok]
  step with layer_wots_fips seed validSeed p pn sig root sk a index wotsRoom as ⟨sig1,written,len⟩
  have fit : sig1.length+p.hp.val*N.val≤Usize.max := by omega
  have buildPath (t : Nodes N) (tOk : cachedTree P (bytes sk.val) pub j.val (loc p.hp.val tree leaf j.val).1 t) :
      CacheopsRust.cache.append_auth_path t p.hp index sig1 ⦃ out => bytes out.val=bytes sig.val++part ⦄ := by
    apply WP.spec_mono (append_auth_path_of_built P (bytes sk.val) pub a' t p.hp index sig1 ht.symm valid.hp_le
      (by rw [ht];exact idx) tOk.1 (by rw [addressEq];exact tOk.2) (by rwa [ht]))
    intro out ⟨pack,_⟩
    rw [pack,written,List.append_assoc]
    rfl
  have joinedPath (active : j.val<ParallelCached.activeLayers P (hit.map fun rows => rows.val.map fun row => bytes row.val)) :
      ParallelCachedAuthRead.copy ⟨0#u32,p.hp⟩ p.hp cells sig1 j ⦃ out => bytes out.val=bytes sig.val++part ⦄ := by
    apply WP.spec_mono (readOk j active sig1 fit)
    intro out packed
    rw [packed,written,List.append_assoc]
    congr 1
    simp only [part,Spec.xmssSign,ht]
    congr 1
    apply List.flatMap_congr
    intro h mem
    have bound : h<P.hp := by rw [ht];exact List.mem_range.mp mem
    rw [←ht,loc_auth P valid _ _ _ _ _ _ bound]
    simp only [ht,leafEq,addressEq,pub]
  have readRoot (out : alloc.vec.Vec U8) (pack : bytes out.val=bytes sig.val++part) :=
    recover_layer_fips seed validSeed p pn index idx out (alloc.vec.Vec.len sig) root a (bytes sig.val) part
      (by simp [alloc.vec.Vec.len]) pack segment
  have outSize (out : alloc.vec.Vec U8) (pack : bytes out.val=bytes sig.val++part) :
      out.length=sig.length+(2*N.val+3+p.hp.val)*N.val := by
    have eq := congrArg List.length pack
    simpa only [bytes_length,List.length_append,segment,alloc.vec.Vec.length] using eq
  simp only [lift,bind_ok]
  step as ⟨last,lastVal⟩
  have lastEq : last.val=p.d.val-1 := by rwa [cast] at lastVal
  by_cases final : j=last
  · simp only [final,↓reduceIte]
    have onTop : j.val=p.d.val-1 := by rw [final,lastEq]
    step with buildPath top (topOk onTop) as ⟨out,pack⟩
    exact ⟨pack,outSize _ pack,by omega⟩
  · simp only [final,↓reduceIte]
    have notLast : j.val≠p.d.val-1 := by
      intro eq
      exact final (UScalar.eq_of_val_eq (eq.trans lastEq.symm))
    step as ⟨pen,penVal⟩
    by_cases penultimate : pen=UScalar.cast .Usize p.d
    · simp only [penultimate,↓reduceIte]
      have onPen : j.val+2=p.d.val := by
        rw [←penVal,penultimate,cast]
      cases hhit : hit with
      | none =>
        simp only
        have active : j.val < ParallelCached.activeLayers P (hit.map fun rows => rows.val.map fun row => bytes row.val) := by
          simp [ParallelCached.activeLayers,hhit,depth];omega
        step with joinedPath active as ⟨out,pack⟩
        step with readRoot out pack as ⟨outRoot,rootEq⟩
        exact ⟨pack,outSize _ pack,fun _ => rootEq⟩
      | some t =>
        simp only
        obtain ⟨size,built⟩ := hitOk t hhit onPen
        step with buildPath t ⟨size,built⟩ as ⟨out,pack⟩
        step with slhdsa.cache.root t (by rw [size];exact treeSize_pos _) as ⟨outRoot,rootEq⟩
        refine ⟨pack,outSize _ pack,?_⟩
        intro _
        rw [rootEq,built_root_eq_fips size built,←addressEq]
        exact (Spec.xmss_correct P valid (bytes root.val) (bytes sk.val) pub index.val a' (by rwa [ht])).symm
    · simp only [penultimate,↓reduceIte]
      have notPen : j.val+2≠p.d.val := by
        intro eq
        apply penultimate
        apply UScalar.eq_of_val_eq
        rw [penVal,cast,eq]
      have active : j.val < ParallelCached.activeLayers P (hit.map fun rows => rows.val.map fun row => bytes row.val) := by
        unfold ParallelCached.activeLayers
        rw [depth]
        split <;> omega
      step with joinedPath active as ⟨out,pack⟩
      step as ⟨succ,succVal⟩
      have more : succ<alloc.vec.Vec.len layers := by
        change succ.val < _
        rw [succVal,alloc.vec.Vec.len_val,count]
        omega
      simp only [more,↓reduceIte]
      step with readRoot out pack as ⟨outRoot,rootEq⟩
      exact ⟨pack,outSize _ pack,fun _ => rootEq⟩

/-- Starting with the FORS prefix and recovered root, the complete post-join
loop appends the FIPS hypertree signature in layer order. The top-tree path
and a possible penultimate cache hit are supplied by their construction
invariants. All other paths come from the joined XMSS slots. -/
theorem hypertree_fips {N : Usize} (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk : Array U8 N) (seed : ForestSeed N) (validSeed : seed.valid)
    (top : Nodes N) (hit : Option (Nodes N)) (layers : Layers)
    (cells : alloc.vec.Vec (Option (Array U8 N))) (sig : alloc.vec.Vec U8)
    (root : Array U8 N) (tree leaf : Nat)
    (table : LayerTable p.hp.val tree leaf p.d.val layers)
    (leafBound : leaf<2^p.hp.val)
    (topOk : cachedTree (seed.param p) (bytes sk.val) (bytes seed.public.val)
      (p.d.val-1) (loc p.hp.val tree leaf (p.d.val-1)).1 top)
    (hitOk : ∀ t, hit=some t →
      cachedTree (seed.param p) (bytes sk.val) (bytes seed.public.val)
        (p.d.val-2) (loc p.hp.val tree leaf (p.d.val-2)).1 t)
    (readOk : joinedPaths p (seed.param p) (bytes sk.val) (bytes seed.public.val) tree leaf
      (ParallelCached.activeLayers (seed.param p) (hit.map fun rows => rows.val.map fun row => bytes row.val)) cells)
    (room : sig.length+p.d.val*((2*N.val+3+p.hp.val)*N.val)≤Usize.max) :
    hypertree ⟨⟨layers.deref,0⟩,0#usize⟩ p sk seed top hit layers cells sig root ⦃ out =>
      bytes out.val=bytes sig.val ++
        Spec.htSign (seed.param p) (bytes root.val) (bytes sk.val) (bytes seed.public.val) tree leaf ⦄ := by
  let P := seed.param p
  let pub := bytes seed.public.val
  let sec := bytes sk.val
  let width := (2*N.val+3+p.hp.val)*N.val
  let prefixAt := fun j => (List.range j).foldl (Spec.htLayer P sec pub) ([],bytes root.val,tree,leaf)
  have ht : P.hp=p.hp.val := (seed_dims seed p).1
  have depth : P.d=p.d.val := (seed_dims seed p).2
  have count : layers.length=p.d.val := table.1
  unfold hypertree
  apply loop.spec_decr_nat (measure := fun q : LayerState N => p.d.val-q.1.count.val)
    (inv := fun q => q.1.iter.slice=layers.deref ∧ q.1.iter.i=q.1.count.val ∧
      q.1.count.val≤p.d.val ∧ q.2.1=hit ∧
      bytes q.2.2.1.val=bytes sig.val++(prefixAt q.1.count.val).1 ∧
      q.2.2.1.length=sig.length+q.1.count.val*width ∧
      (q.1.count.val<p.d.val → bytes q.2.2.2.val=(prefixAt q.1.count.val).2.1))
  · rintro ⟨it,curHit,cur,previous⟩ ⟨slice,index,upper,hitEq,prior,size,prevRoot⟩
    simp only at slice index upper hitEq prior size prevRoot ⊢
    subst curHit
    have rawCount : layers.val.length=p.d.val := count
    have atSize : it.iter.slice.length=p.d.val := by
      rw [slice]
      simpa [alloc.vec.Vec.deref, Slice.length] using rawCount
    by_cases more : it.count.val<p.d.val
    · let inner := {it.iter with i:=it.iter.i+1}
      have inRange : it.count.val<layers.val.length := by rwa [rawCount]
      let row := layers.val[it.count.val]!
      have get : core.slice.iter.IteratorSliceIter.next it.iter=ok (some row,inner) := by
        simp [core.slice.iter.IteratorSliceIter.next,row,inner,slice,index,
          alloc.vec.Vec.deref,inRange]
      obtain ⟨⟨tag,next⟩,take,tagEq,iterEq,inc⟩ := spec_imp_exists
        (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
          (core.iter.traits.iterator.IteratorSliceIter (address.Adrs × U32)) it row inner
          (by change core.slice.iter.IteratorSliceIter.next it.iter ⦃ _ ⦄;rw [get];simp)
          (by scalar_tac))
      subst tag
      have fits : cur.length+width≤Usize.max := by
        have budget := Nat.mul_le_mul_right width more
        rw [Nat.succ_mul] at budget
        exact (show cur.length+width≤sig.length+p.d.val*width by omega).trans room
      obtain ⟨out,run,correct⟩ := spec_imp_exists
        (hypertree_step p pn sk seed validSeed top hit layers cells it next cur previous
          it.count row.1 row.2 tree leaf take count more (table.2 _ more) leafBound
          (fun eq => by rw [eq]; exact topOk)
          (fun t found onPen => by rw [show it.count.val=p.d.val-2 by omega]; exact hitOk t found)
          readOk fits)
      rw [run]
      cases out with
      | done _ => exact correct.elim
      | cont q =>
        rcases q with ⟨it',hit',out,root'⟩
        obtain ⟨rfl,rfl,packed,outSize,outRoot⟩ := correct
        simp only [step_simps]
        have pos : (prefixAt it.count.val).2.2=loc p.hp.val tree leaf it.count.val := by
          simpa only [←ht] using position_fold P sec pub (bytes root.val) tree leaf it.count.val
        have rowEq := table.2 _ more
        have aEq : adrsS (toSlhAdrs row.1)=addr it.count.val (prefixAt it.count.val).2.2.1 :=
          (congrArg Prod.fst rowEq).trans (congrArg (fun x => addr it.count.val x.1) pos).symm
        have lEq : row.2.val=(prefixAt it.count.val).2.2.2 :=
          (congrArg Prod.snd rowEq).trans (congrArg Prod.snd pos).symm
        have nextFold : prefixAt (it.count.val+1)=Spec.htLayer P sec pub (prefixAt it.count.val) it.count.val := by
          simp only [prefixAt,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
        refine ⟨iterEq ▸ slice,?_,by omega,?_,?_,?_,by omega⟩
        · rw [iterEq,inc];change it.iter.i+1=_;omega
        · rw [packed,prior,inc,nextFold,aEq,lEq,prevRoot more]
          simp [Spec.htLayer,addr,List.append_assoc,sec,pub,P]
        · rw [outSize,size,inc]
          change sig.length+it.count.val*width+width=sig.length+(it.count.val+1)*width
          rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
        · intro live
          rw [inc] at live ⊢
          rw [outRoot live,nextFold,aEq,lEq,prevRoot more]
          rfl
    · have endIt : core.slice.iter.IteratorSliceIter.next it.iter=ok (none,it.iter) := by
        have stop : it.iter.slice.val.length ≤ it.iter.i := by
          change it.iter.slice.length ≤ it.iter.i
          rw [atSize,index];omega
        simp [core.slice.iter.IteratorSliceIter.next,stop]
      obtain ⟨⟨tag,next⟩,take,tagEq,_,_⟩ := spec_imp_exists
        (core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec
          (core.iter.traits.iterator.IteratorSliceIter (address.Adrs × U32)) it it.iter
          (by change core.slice.iter.IteratorSliceIter.next it.iter ⦃ _ ⦄;rw [endIt];simp))
      subst tag
      unfold hypertree.body
      rw [take]
      simp only [step_simps]
      simpa only [Spec.htSign_eq,←depth,show it.count.val=p.d.val by omega] using prior
  · exact ⟨rfl,rfl,Nat.zero_le _,rfl,by simp [prefixAt],by simp,fun _ => rfl⟩

end CacheopsRust.cache.parallelSign
