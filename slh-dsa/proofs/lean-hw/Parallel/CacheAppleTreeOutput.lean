import Parallel.CacheAppleXmssOutput

namespace CacheopsRust.cache.parallelSign.AppleAllocator
open slhdsa.cache.endtoend

/-- The dense builder passes adjacent child and parent slices within its
    allocated vector, including the single root in the last iteration. -/
theorem dense_parent_slices (hp h : Nat) (inside : h<hp) :
    let leaves := 2^hp
    let count := 2^(hp-(h+1))
    levelOff hp h=2*leaves-4*count ∧ levelOff hp (h+1)=2*leaves-2*count ∧
      levelOff hp h+2*count=levelOff hp (h+1) ∧ levelOff hp (h+1)+count≤treeSize hp := by
  dsimp only
  have ex : hp+1-h=hp-(h+1)+2 := by omega
  have ey : hp+1-(h+1)=hp-(h+1)+1 := by omega
  have fit : 2^(hp-(h+1)+1)≤2^hp := Nat.pow_le_pow_right (by decide) (by omega)
  have pos := Nat.two_pow_pos (hp-(h+1))
  simp only [levelOff,treeSize,ex,ey,Nat.pow_succ] at fit ⊢
  omega

private theorem dense_rows {α : Type} (height first : Nat) (row node : Nat → Nat → α)
    (leaf : Nat → α) (parent : Nat → Nat → α → α → α)
    (leafNode : ∀ i, node i 0=leaf i)
    (parentNode : ∀ i h, node i (h+1)=parent (h+1) i (node (2*i) h) (node (2*i+1) h))
    (leaves : ∀ i<2^height, row 0 i=leaf (first*2^height+i))
    (parents : ∀ h<height, ∀ i<2^(height-(h+1)), row (h+1) i=
      parent (h+1) (first*2^(height-(h+1))+i) (row h (2*i)) (row h (2*i+1))) :
    ∀ h≤height, ∀ i<2^(height-h), row h i=node (first*2^(height-h)+i) h := by
  intro h
  induction h with
  | zero => simpa [leafNode] using leaves
  | succ h ih =>
    intro hh i inside
    have step : height-h = (height-(h+1))+1 := by omega
    have size : 2^(height-h) = 2^(height-(h+1))*2 := by rw [step,Nat.pow_succ]
    have left : 2*i<2^(height-h) := by omega
    have right : 2*i+1<2^(height-h) := by omega
    rw [parentNode _ h, parents h (by omega) i inside,ih (by omega) _ left,ih (by omega) _ right]
    simp only [size,← Nat.mul_assoc,Nat.mul_add,Nat.mul_comm 2 (first * _),
      Nat.add_assoc]

/-- A dense subtree can start at any XMSS node index. Each packed parent
    consumes consecutive nodes from the preceding level. -/
theorem dense_subtree_nodes (p : Spec.Params) (sk pk : Spec.Bytes) (a : Spec.Adrs)
    (height first : Nat) (row : Nat → Nat → Spec.Bytes)
    (leaves : ∀ i<2^height, row 0 i = Spec.wotsPkGen p sk pk
      {a.setTypeAndClear Spec.WOTS_HASH with keypair := first*2^height+i})
    (parents : ∀ h<height, ∀ i<2^(height-(h+1)), row (h+1) i =
      Spec.H p pk {a.setTypeAndClear Spec.TREE with word2 := h+1, word3 := first*2^(height-(h+1))+i}
        (row h (2*i) ++ row h (2*i+1))) :
    ∀ h≤height, ∀ i<2^(height-h), row h i = Spec.xmssNode p sk (first*2^(height-h)+i) h pk a := by
  exact dense_rows height first row (fun i h => Spec.xmssNode p sk i h pk a) _
    (fun z i l r => Spec.H p pk {a.setTypeAndClear Spec.TREE with word2 := z, word3 := i} (l++r))
    (fun _ => rfl) (fun _ _ => rfl) leaves parents

/-- An authentication job selected from a valid leaf always fits the
    32-bit working range required by the dense worker. -/
theorem dense_sibling_range (leaf : BitVec 32) (hp h : Nat)
    (levels : hp≤32) (live : h<hp) (valid : leaf.toNat<2^hp) :
    ((((leaf >>> (h &&& 31)) ^^^ (1 : BitVec 32)).toNat)+1)*2^h≤2^32 := by
  have mask : h &&& 31=h := by
    change h &&& (2^5-1)=h
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  have split : 2^(hp-h)*2^h=2^hp := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have q := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).2 (split.symm ▸ valid)
  have one : 1<2^(hp-h) := lt_of_lt_of_le (by decide : 1<2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mask,BitVec.toNat_xor,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change ((leaf.toNat/2^h ^^^ 1)+1)*2^h≤2^32
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.xor_lt_two_pow q one))).trans
    (split ▸ Nat.pow_le_pow_right (by decide) levels)

/-- The batched XMSS worker shifts the subtree index to its first leaf,
    shifts back to the current height, then adds the lane. All three
    word operations agree with the index used by the dense subtree proof. -/
theorem dense_worker_index (first : BitVec 32) (height level lane : Nat)
    (within : level≤height) (fits : (first.toNat+1)*2^height≤2^32)
    (inside : lane<2^(height-level)) :
    ((((first <<< height) >>> level) + BitVec.ofNat 32 lane).toNat) =
      first.toNat*2^(height-level)+lane := by
  have leafBound : first.toNat*2^height<2^32 := by
    rw [Nat.add_mul,Nat.one_mul] at fits
    have := Nat.two_pow_pos height
    omega
  have split : 2^height=2^(height-level)*2^level := by
    rw [← Nat.pow_add,Nat.sub_add_cancel within]
  have divisor := Nat.two_pow_pos level
  have rowFits : (first.toNat+1)*2^(height-level)≤2^32 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).trans fits
  rw [Nat.add_mul,Nat.one_mul] at rowFits
  have cellBound : first.toNat*2^(height-level)+lane<2^32 := by omega
  rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt leafBound,Nat.shiftRight_eq_div_pow,split,← Nat.mul_assoc,
    Nat.mul_div_cancel _ divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : lane<2^32),
    Nat.mod_eq_of_lt cellBound]

/-- A worker supplying leaves and parents at their native word addresses
    returns the requested specification node, including height zero. -/
theorem dense_worker_root (p : Spec.Params) (sk pk : Spec.Bytes) (a : Spec.Adrs)
    (first : BitVec 32) (height : Nat) (fits : (first.toNat+1)*2^height≤2^32)
    (row : Nat → Nat → Spec.Bytes) :
    let index := fun (z i : Nat) => (((first <<< height) >>> z) + BitVec.ofNat 32 i).toNat
    (∀ i<2^height, row 0 i = Spec.wotsPkGen p sk pk
      {a.setTypeAndClear Spec.WOTS_HASH with keypair := index 0 i}) →
    (∀ h<height, ∀ i<2^(height-(h+1)), row (h+1) i =
      Spec.H p pk {a.setTypeAndClear Spec.TREE with word2 := h+1, word3 := index (h+1) i}
        (row h (2*i) ++ row h (2*i+1))) →
    row height 0 = Spec.xmssNode p sk first.toNat height pk a := by
  dsimp only
  intro leaves parents
  apply Eq.trans (dense_subtree_nodes p sk pk a height first.toNat row ?_ ?_ height le_rfl 0 (by simp))
  · simp
  · intro i hi
    simpa only [dense_worker_index first height 0 i (Nat.zero_le _) fits (by simpa using hi),
      Nat.sub_zero] using leaves i hi
  · intro h hh i hi
    simpa only [dense_worker_index first height (h+1) i hh fits hi] using parents h hh i hi

/-- A FORS signing ticket adds the tree offset to the selected sibling.
    This global index and every leaf below it fit the worker's 32-bit fields. -/
theorem fors_ticket_index (p : Spec.Params) (valid : p.Valid) (tree digit : BitVec 32)
    (h : Nat) (live : h<p.a) (which : tree.toNat<p.k) (decoded : digit.toNat<2^p.a) :
    let first := (tree <<< (p.a-h)) + ((digit >>> h) ^^^ 1)
    first.toNat = tree.toNat*2^(p.a-h)+((digit.toNat/2^h) ^^^ 1) ∧
      (first.toNat+1)*2^h≤2^32 := by
  have split : 2^(p.a-h)*2^h=2^p.a := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have q := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).2 (split.symm ▸ decoded)
  have one : 1<2^(p.a-h) := lt_of_lt_of_le (by decide : 1<2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have sib := Nat.xor_lt_two_pow q one
  have forest : p.k*2^p.a ≤ 2^32 :=
    (Nat.mul_le_mul valid.k_le (Nat.pow_le_pow_right (by decide) valid.a_le)).trans (by decide)
  have endRow := Nat.mul_le_mul_right (2^(p.a-h)) (Nat.succ_le_of_lt which)
  rw [Nat.succ_mul] at endRow
  have indexBound : tree.toNat*2^(p.a-h)+((digit.toNat/2^h) ^^^ 1)+1≤p.k*2^(p.a-h) := by omega
  have fits := Nat.mul_le_mul_right (2^h) indexBound
  rw [Nat.mul_assoc,split] at fits
  have limit := fits.trans forest
  have row := Nat.le_mul_of_pos_right (tree.toNat*2^(p.a-h)+((digit.toNat/2^h) ^^^ 1)+1) (Nat.two_pow_pos h)
  dsimp only
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : tree.toNat*2^(p.a-h)<2^32),BitVec.toNat_xor,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  simp only [show (1 : BitVec 32).toNat=1 from rfl, Nat.mod_eq_of_lt
    (by omega : tree.toNat*2^(p.a-h)+((digit.toNat/2^h) ^^^ 1)<2^32)]
  exact ⟨True.intro,limit⟩

/-- The FORS worker reduces adjacent children in place. Its 32-bit row starts
    and lane indices identify the leaves and parents of Algorithm 15. -/
theorem dense_fors_worker_root (p : Spec.Params) (sk pk : Spec.Bytes) (a : Spec.Adrs)
    (first : BitVec 32) (height : Nat) (fits : (first.toNat+1)*2^height≤2^32)
    (row : Nat → Nat → Spec.Bytes) :
    let index := fun (z i : Nat) => ((first <<< (height-z)) + BitVec.ofNat 32 i).toNat
    (∀ i<2^height, row 0 i = Spec.F p pk {a with word2 := 0, word3 := index 0 i}
      (Spec.forsSkGen p sk pk a (index 0 i))) →
    (∀ h<height, ∀ i<2^(height-(h+1)), row (h+1) i =
      Spec.H p pk {a with word2 := h+1, word3 := index (h+1) i}
        (row h (2*i) ++ row h (2*i+1))) →
    row height 0 = Spec.forsNode p sk first.toNat height pk a := by
  dsimp only
  intro leaves parents
  have addr (z i : Nat) (hi : i<2^(height-z)) :
      ((first <<< (height-z)) + BitVec.ofNat 32 i).toNat = first.toNat*2^(height-z)+i := by
    have bound := (Nat.mul_le_mul_left (first.toNat+1)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le height z))).trans fits
    simpa using dense_worker_index first (height-z) 0 i (Nat.zero_le _) bound (by simpa using hi)
  apply Eq.trans (dense_rows height first.toNat row (fun i h => Spec.forsNode p sk i h pk a)
    (fun i => Spec.F p pk {a with word2 := 0, word3 := i} (Spec.forsSkGen p sk pk a i))
    (fun z i l r => Spec.H p pk {a with word2 := z, word3 := i} (l++r))
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ height le_rfl 0 (by simp))
  · simp
  · intro i hi
    have loc := addr 0 i (by simpa using hi)
    simp only [Nat.sub_zero] at loc
    have value := leaves i hi
    simp only [Nat.sub_zero] at value
    rw [loc] at value
    exact value
  · intro h hh i hi
    simpa only [addr (h+1) i hi] using parents h hh i hi

/-- Induction across a native dispatcher's batch threshold. Recursive
    calls use 32-bit child indices and retain the parent's leaf range. -/
theorem recursive_worker_root {α : Type} (cutoff maxHeight : Nat) (run : BitVec 32 → Nat → α)
    (node : Nat → Nat → α) (parent : Nat → Nat → α → α → α)
    (specStep : ∀ i z, node i (z+1)=parent i (z+1) (node (2*i) z) (node (2*i+1) z))
    (batch : ∀ i z, z≤cutoff → z≤maxHeight → (i.toNat+1)*2^z≤2^32 → run i z=node i.toNat z)
    (recur : ∀ i z, cutoff<z+1 → z+1≤maxHeight → (i.toNat+1)*2^(z+1)≤2^32 →
      run i (z+1)=parent i.toNat (z+1) (run (i <<< 1) z) (run ((i <<< 1)+1) z))
    (height : Nat) (i : BitVec 32) (allowed : height≤maxHeight) (fits : (i.toNat+1)*2^height≤2^32) :
    run i height=node i.toNat height := by
  induction height generalizing i with
  | zero => exact batch i 0 (Nat.zero_le _) allowed fits
  | succ z ih =>
    by_cases small : z+1≤cutoff
    · exact batch i _ small allowed fits
    · have bound : ((i.toNat+1)*2)*2^z≤2^32 := by
        rwa [Nat.mul_assoc,Nat.mul_comm 2 (2^z),← Nat.pow_succ]
      have doubled := (Nat.le_mul_of_pos_right ((i.toNat+1)*2) (Nat.two_pow_pos z)).trans bound
      have left : (i <<< 1).toNat=2*i.toNat := by
        rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
        omega
      have right : ((i <<< 1)+1).toNat=2*i.toNat+1 := by
        rw [BitVec.toNat_add,left,show (1 : BitVec 32).toNat=1 from rfl,Nat.mod_eq_of_lt (by omega)]
      have child (idx : BitVec 32) (inside : idx.toNat+1≤(i.toNat+1)*2) :
          (idx.toNat+1)*2^z≤2^32 := (Nat.mul_le_mul_right _ inside).trans bound
      rw [recur i z (by omega) allowed fits,ih _ (by omega) (child _ (by rw [left]; omega)),
        ih _ (by omega) (child _ (by rw [right]; omega)),left,right,specStep]

/-- The SHA-2 signing dispatcher hands FORS heights through seven to its
    dense worker and recursively hashes children above that threshold. -/
theorem fors_dispatch_root (p : Spec.Params) (sk pk : Spec.Bytes) (a : Spec.Adrs)
    (run : BitVec 32 → Nat → Spec.Bytes)
    (batch : ∀ i z, z≤7 → (i.toNat+1)*2^z≤2^32 → run i z=Spec.forsNode p sk i.toNat z pk a)
    (recur : ∀ i z, 7<z+1 → z+1≤14 → (i.toNat+1)*2^(z+1)≤2^32 →
      run i (z+1)=Spec.H p pk {a with word2 := z+1, word3 := i.toNat}
        (run (i <<< 1) z ++ run ((i <<< 1)+1) z))
    (height : Nat) (i : BitVec 32) (allowed : height≤14) (fits : (i.toNat+1)*2^height≤2^32) :
    run i height=Spec.forsNode p sk i.toNat height pk a :=
  recursive_worker_root 7 14 run (fun i z => Spec.forsNode p sk i z pk a)
    (fun i z l r => Spec.H p pk {a with word2 := z, word3 := i} (l++r))
    (fun _ _ => rfl) (fun i z h _ => batch i z h) recur height i allowed fits

/-- The SHA-2 XMSS dispatch uses the same bounded recursion with its
    four-level batch threshold and the cleared TREE address. -/
theorem xmss_dispatch_root (p : Spec.Params) (sk pk : Spec.Bytes) (a : Spec.Adrs)
    (run : BitVec 32 → Nat → Spec.Bytes)
    (batch : ∀ i z, z≤4 → (i.toNat+1)*2^z≤2^32 → run i z=Spec.xmssNode p sk i.toNat z pk a)
    (recur : ∀ i z, 4<z+1 → z+1≤9 → (i.toNat+1)*2^(z+1)≤2^32 →
      run i (z+1)=Spec.H p pk {a.setTypeAndClear Spec.TREE with word2 := z+1, word3 := i.toNat}
        (run (i <<< 1) z ++ run ((i <<< 1)+1) z))
    (height : Nat) (i : BitVec 32) (allowed : height≤9) (fits : (i.toNat+1)*2^height≤2^32) :
    run i height=Spec.xmssNode p sk i.toNat height pk a :=
  recursive_worker_root 4 9 run (fun i z => Spec.xmssNode p sk i z pk a)
    (fun i z l r => Spec.H p pk {a.setTypeAndClear Spec.TREE with word2 := z, word3 := i} (l++r))
    (fun _ _ => rfl) (fun i z h _ => batch i z h) recur height i allowed fits

/-- The generated top tree and each complete cached subtree start at index
    zero. Their level-order layout supplies the tree invariant for readback. -/
theorem dense_cache_tree (p : Spec.Params) (sk pk : Spec.Bytes) (a : Spec.Adrs)
    (nodes : List Spec.Bytes) (length : nodes.length=treeSize p.hp)
    (leaves : ∀ i<2^p.hp, nodes[i]! = Spec.wotsPkGen p sk pk
      {a.setTypeAndClear Spec.WOTS_HASH with keypair := i})
    (parents : ∀ h<p.hp, ∀ i<2^(p.hp-(h+1)), nodes[levelOff p.hp (h+1)+i]! =
      Spec.H p pk {a.setTypeAndClear Spec.TREE with word2 := h+1, word3 := i}
        (nodes[levelOff p.hp h+2*i]! ++ nodes[levelOff p.hp h+(2*i+1)]!)) :
    SpecTreeOk p sk pk a nodes := by
  refine ⟨length,?_⟩
  intro h i level inside
  simpa using dense_subtree_nodes p sk pk a p.hp 0 (fun h i => nodes[levelOff p.hp h+i]!)
    (by simpa [levelOff] using leaves) (by simpa using parents) h level i inside

def siblingWord (hp h : Nat) (leaf : BitVec 32) : BitVec 64 :=
  let sibling := ((leaf >>> (h &&& 31)) ^^^ 1).toNat
  (((-1 : BitVec 64) <<< ((hp+1-h) &&& 63)) + ((1 : BitVec 64) <<< ((hp+1) &&& 63))) +
    BitVec.ofNat 64 sibling

/-- The cache slice is a contiguous array of fixed-width nodes. The base,
    extent and lane relation describe its live borrowed representation. -/
structure TreeView (width : Nat) (nodes : List Spec.Bytes) where
  base : Nat
  memory : Nat → BitVec 8
  live : base+nodes.length*width ≤ 2^64
  sizes : ∀ i (hi : i<nodes.length), nodes[i].length=width
  data : ∀ i (hi : i<nodes.length) k (hk : k<nodes[i].length),
    memory (base+i*width+k)=nodes[i][k]

/-- Reconstruct each fixed-width node from the generated vector's returned
    base and byte memory. No independent list of cache values is supplied. -/
def nodeBytes (base width : Nat) (memory : Nat → BitVec 8) (i : Nat) : Spec.Bytes :=
  (List.range width).map fun k => memory (base+i*width+k)

def treeBytes (base count width : Nat) (memory : Nat → BitVec 8) : List Spec.Bytes :=
  (List.range count).map (nodeBytes base width memory)

/-- Any finite sequence of stores outside the borrowed node vector
    preserves every generated node seen by subsequent signing calls. -/
theorem treeBytes_after_stores (base count width : Nat) (memory : Nat → UInt8)
    (stores : List Store) (writes : ∀ s ∈ stores, s.dest.apart ⟨base,count*width⟩) :
    treeBytes base count width (fun a => (stores.foldl (fun m s => s.apply m) memory a).toBitVec)=
      treeBytes base count width (fun a => (memory a).toBitVec) := by
  unfold treeBytes
  apply List.map_congr_left
  intro i hi
  have bound := Nat.mul_le_mul_right width (List.mem_range.mp hi : i<count)
  unfold nodeBytes
  apply List.map_congr_left
  intro k hk
  have elem := List.mem_range.mp hk
  rw [Nat.succ_mul] at bound
  exact congrArg UInt8.toBitVec (stores_preserve_byte stores memory ⟨base,count*width⟩
    (base+i*width+k) (by dsimp; omega) writes)

def TreeView.ofMemory (base count width : Nat) (memory : Nat → BitVec 8)
    (live : base+count*width≤2^64) : TreeView width (treeBytes base count width memory) where
  base := base
  memory := memory
  live := by simpa [treeBytes] using live
  sizes := by intros; simp [treeBytes,nodeBytes]
  data := by intros; simp [treeBytes,nodeBytes]

theorem generated_tree_from_memory (p : Spec.Params) (sk pk : Spec.Bytes) (a : Spec.Adrs)
    (base : Nat) (memory : Nat → BitVec 8) :
    let read := nodeBytes base p.n memory
    (∀ i<2^p.hp, read i=Spec.wotsPkGen p sk pk {a.setTypeAndClear Spec.WOTS_HASH with keypair := i}) →
    (∀ h<p.hp, ∀ i<2^(p.hp-(h+1)), read (levelOff p.hp (h+1)+i)=
      Spec.H p pk {a.setTypeAndClear Spec.TREE with word2 := h+1, word3 := i}
        (read (levelOff p.hp h+2*i) ++ read (levelOff p.hp h+(2*i+1)))) →
    SpecTreeOk p sk pk a (treeBytes base (treeSize p.hp) p.n memory) := by
  intro read leaves parents
  let nodes := treeBytes base (treeSize p.hp) p.n memory
  have lookup (i : Nat) (inside : i<treeSize p.hp) : nodes[i]! = read i := by
    have valid : i<nodes.length := by simpa [nodes,treeBytes] using inside
    simp [getElem!_pos,nodes,treeBytes,inside,read]
  apply dense_cache_tree p sk pk a nodes (by simp [nodes,treeBytes])
  · intro i hi
    have bounded := slhdsa.cache.builder.row_bound (H:=p.hp) (z:=0) (i:=i) (Nat.zero_le _)
      (by simpa [slhdsa.cache.builder.width] using hi)
    rw [lookup _ (by simpa [levelOff] using bounded)]
    exact leaves i hi
  · intro h hh i hi
    have twice : 2^(p.hp-h)=2^(p.hp-(h+1))*2 := by
      rw [show p.hp-h=p.hp-(h+1)+1 by omega,Nat.pow_succ]
    have row (j : Nat) (hj : j<2^(p.hp-h)) := slhdsa.cache.builder.row_bound (Nat.le_of_lt hh) hj
    rw [lookup _ (slhdsa.cache.builder.row_bound hh hi),lookup _ (row _ (by omega)),
      lookup _ (row _ (by omega))]
    exact parents h hh i hi

def TreeView.load (view : TreeView width nodes) (index : BitVec 64) : Option Spec.Bytes :=
  if index.toNat<nodes.length then some ((List.range width).map fun k =>
    view.memory ((BitVec.ofNat 64 view.base+index*BitVec.ofNat 64 width+BitVec.ofNat 64 k).toNat))
  else none

theorem TreeView.load_node (view : TreeView width nodes) (index : BitVec 64) (inside : index.toNat<nodes.length) :
    view.load index=some nodes[index.toNat] := by
  unfold TreeView.load
  rw [ite_eq_left inside]
  apply congrArg some
  apply List.ext_getElem (by simp [view.sizes _ inside])
  intro k hk hk'
  have small : k<width := by simpa using hk
  have endRow := Nat.mul_le_mul_right width (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at endRow
  have room := view.live
  have addr : view.base+index.toNat*width+k<2^64 := by omega
  have word : index*BitVec.ofNat 64 width=BitVec.ofNat 64 (index.toNat*width) := by
    simp [BitVec.ofNat_mul]
  simp only [List.getElem_map,List.getElem_range,word,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addr]
  exact view.data _ inside k hk'

def cachedWalk (view : TreeView width nodes) (hp : Nat) (leaf : BitVec 32) :=
  walkAuth 0 (fun h _ => view.load (siblingWord hp h.toNat leaf)) hp 0 0 (BitVec.ofNat 64 hp)

/-- The native cache loop increments height and decrements the exponent
    used to find the next level. Its post-append test exits at height hp. -/
theorem cached_height_step (hp h : Nat) (levels : hp≤9) (inside : h<hp) :
    let left := BitVec.ofNat 32 (hp+1-h)
    left-1=BitVec.ofNat 32 (hp+1-(h+1)) ∧
      (left-1=1 ↔ h+1=hp) ∧ BitVec.ofNat 32 h+1=BitVec.ofNat 32 (h+1) := by
  have natStep : hp+1-h=(hp+1-(h+1))+1 := by omega
  dsimp only
  have down : BitVec.ofNat 32 (hp+1-h)-1=BitVec.ofNat 32 (hp+1-(h+1)) := by
    rw [natStep,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel ..
  rw [down,BitVec.ofNat_add]
  refine ⟨rfl,⟨fun eq => ?_,fun eq => by simp [eq]⟩,rfl⟩
  have hval := congrArg BitVec.toNat eq
  change (hp+1-(h+1))%(2^32)=1 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

theorem cached_xmss_layer (p : Spec.Params) (valid : p.Valid) (sk pk message : Spec.Bytes)
    (adrs : Spec.Adrs) (leaf : BitVec 32) (bounded : leaf.toNat<2^p.hp) (nodes : List Spec.Bytes)
    (tree : SpecTreeOk p sk pk adrs nodes) (view : TreeView p.n nodes) :
    let wots := Spec.wotsSign p message sk pk {adrs.setTypeAndClear Spec.WOTS_HASH with keypair := leaf.toNat}
    ∃ rows, cachedWalk view p.hp leaf=some rows ∧
      ∀ {first last prior}, first.contains prior → Appends first (wots :: rows) last →
        last.contains (prior++Spec.xmssSign p message sk leaf.toNat pk adrs) := by
  intro wots
  let row := fun h => nodes[slhdsa.cache.pathIndex p.hp leaf.toNat h]!
  have walk := walkAuth_complete 0 0 p.hp (fun h _ => view.load (siblingWord p.hp h.toNat leaf))
    row valid.hp_pos (by have := valid.hp_le; omega)
  have step (h : Nat) (_ : 0≤h) (hh : h<0+p.hp) :
      view.load (siblingWord p.hp (BitVec.ofNat 64 h).toNat leaf)=some (row h) := by
    have live : h<p.hp := by omega
    have hi : (BitVec.ofNat 64 h).toNat=h := Nat.mod_eq_of_lt (by have := valid.hp_le; omega)
    rw [hi]
    have found := cached_auth_machine_index 64 p.hp h leaf (Or.inr rfl) valid.hp_le live bounded
    change (siblingWord p.hp h leaf).toNat=slhdsa.cache.pathIndex p.hp leaf.toNat h ∧ _ at found
    have inTree : (siblingWord p.hp h leaf).toNat<nodes.length := by rw [tree.1]; exact found.2
    rw [view.load_node _ inTree]
    have inRow : slhdsa.cache.pathIndex p.hp leaf.toNat h<nodes.length := found.1 ▸ inTree
    simp [row,found.1,List.getElem?_eq_getElem inRow]
  refine ⟨(List.range p.hp).map row,?_,?_⟩
  · simpa [cachedWalk,List.range_eq_range'] using walk (fun h lo hi => by simpa using step h lo hi)
  intro first last prior stored steps
  have bytes := steps.contents stored
  have rows : ((List.range p.hp).map row).flatten=cachedAuthPath p nodes leaf.toNat := by
    simp [row,cachedAuthPath,List.flatMap_def,slhdsa.cache.pathIndex,levelOff,Nat.shiftRight_eq_div_pow]
  rw [List.flatten_cons,rows,cachedAuthPath_eq p sk pk adrs nodes leaf.toNat bounded tree] at bytes
  exact bytes

/-- The penultimate cache-hit route reads the last node at the saved
    machine-word address and copies it to the next layer's message slot. -/
theorem cached_next_root (p : Spec.Params) (valid : p.Valid) (sk pk : Spec.Bytes) (a : Spec.Adrs)
    (nodes : List Spec.Bytes) (tree : SpecTreeOk p sk pk a nodes) (view : TreeView p.n nodes) :
    let width := BitVec.ofNat 64 p.n
    let last := BitVec.ofNat 64 view.base + BitVec.ofNat 64 nodes.length*width-width
    (List.range p.n).map (fun k => view.memory ((last+BitVec.ofNat 64 k).toNat)) =
      Spec.xmssNode p sk 0 p.hp pk a := by
  have pos : 0<nodes.length := by
    rw [tree.1,treeSize,pow_succ]
    have := Nat.two_pow_pos p.hp
    omega
  let i := nodes.length-1
  have inside : i<nodes.length := by dsimp [i]; omega
  have fits : i<2^64 := by
    have widthPos : 0<p.n := by rcases valid.n_cases with h|h|h <;> omega
    have lower := Nat.le_mul_of_pos_right nodes.length widthPos
    have upper := view.live
    omega
  have ix : (BitVec.ofNat 64 i).toNat=i := Nat.mod_eq_of_lt fits
  have read := view.load_node (BitVec.ofNat 64 i) (by rwa [ix])
  simp only [TreeView.load,ix,ite_eq_left inside,Option.some.injEq] at read
  have off : levelOff p.hp p.hp=i := by
    simp only [i,tree.1,levelOff,treeSize,show p.hp+1-p.hp=1 by omega,pow_one]
    omega
  have root := tree.2 p.hp 0 (Nat.le_refl _) (by simp)
  simp only [off,Nat.add_zero,getElem!_pos nodes i inside] at root
  have count : nodes.length=i+1 := by dsimp [i]; omega
  have stride : BitVec.ofNat 64 nodes.length*BitVec.ofNat 64 p.n =
      BitVec.ofNat 64 i*BitVec.ofNat 64 p.n+BitVec.ofNat 64 p.n := by
    rw [count,BitVec.ofNat_add,BitVec.add_mul]; simp
  dsimp only
  rw [stride,← BitVec.add_assoc,BitVec.add_sub_cancel]
  exact read.trans root

/-- The final node read by cached key generation supplies both returned key
    buffers. A signature read back from the public signer can therefore be
    verified with the returned public key for the original message and context. -/
theorem generated_cache_round_trip (p : Spec.Params) (valid : p.Valid)
    (seed prf pub : Spec.Bytes) (hs : seed.length=p.n) (hr : prf.length=p.n) (hp : pub.length=p.n)
    (nodes : List Spec.Bytes)
    (tree : SpecTreeOk p seed pub {Spec.Adrs.zero with layer := p.d-1} nodes)
    (view : TreeView p.n nodes) :
    let last := BitVec.ofNat 64 view.base + BitVec.ofNat 64 nodes.length*BitVec.ofNat 64 p.n -
      BitVec.ofNat 64 p.n
    let root := (List.range p.n).map fun k => view.memory ((last+BitVec.ofNat 64 k).toNat)
    let secret := seed++prf++pub++root
    let publicKey := pub++root
    (secret,publicKey)=Spec.slhKeygenInternal p seed prf pub ∧
      ∀ message context randomness signature, context.length≤255 →
        signature=Spec.slhSignInternal p (Spec.withContext message context) secret randomness →
        Spec.slhVerify p message signature context publicKey=true := by
  dsimp only
  rw [cached_next_root p valid seed pub _ nodes tree view]
  refine ⟨rfl,?_⟩
  intro message context randomness signature short returned
  obtain ⟨wellFormed,publicEq⟩ := Spec.keygen_keyOk p valid seed prf pub hs hr hp
  change Spec.slhVerify p message signature context (Spec.slhKeygenInternal p seed prf pub).2=true
  rw [returned,publicEq]
  unfold Spec.slhVerify
  rw [ite_eq_right (Nat.not_lt_of_ge short)]
  exact Spec.slh_complete_internal p valid (Spec.withContext message context)
    (Spec.slhKeygenInternal p seed prf pub).1 randomness wellFormed

/-- Comparing the advanced 40-byte record cursor with the saved end
    detects exactly the last layer, even if the one-past address wraps. -/
theorem layer_record_step (base : BitVec 64) (count layer : Nat) (inside : layer<count)
    (fits : count*40<2^64) :
    let cursor := base+BitVec.ofNat 64 (layer*40)
    let endPtr := base+BitVec.ofNat 64 (count*40)
    cursor+40=base+BitVec.ofNat 64 ((layer+1)*40) ∧ (cursor+40=endPtr ↔ layer+1=count) := by
  dsimp only
  have next : base+BitVec.ofNat 64 (layer*40)+40=base+BitVec.ofNat 64 ((layer+1)*40) := by
    rw [Nat.succ_mul,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  refine ⟨next,⟨fun eq => ?_,fun eq => by rw [next,eq]⟩⟩
  rw [next,BitVec.add_right_inj] at eq
  have val := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt (show (layer+1)*40<2^64 by omega)] at val
  omega

end CacheopsRust.cache.parallelSign.AppleAllocator
