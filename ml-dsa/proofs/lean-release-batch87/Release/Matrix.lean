import Release.RejPoly

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling.parallel module_lattice.algebra
open ml_dsa.sampling.parallel.expand_matrix.CoSched.Insts.KeccakBackendsBackendClosure
open ArrayNttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B08.Insts.Ml_dsaSamplingParallelMatrix
namespace MlRelease.Matrix
open Wire DecodeStrict

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

abbrev Mat := Array NttVector 8#usize
abbrev Ref := _root_.Array (_root_.Array Spec.Ntt.Poly)
abbrev Nonce := Array U8 2#usize
abbrev atIndex {α : Type} {n : Usize} (a : Array α n) (i : Nat) (h : i < n.val) := a.val[i]'(by simp; omega)

private def collect {α : Type} (f : Nat → Option α) (n : Nat) :=
  (List.range n).foldl (fun acc i => match acc with
    | none => none
    | some a => match f i with
      | none => none
      | some x => some (a.push x)) (some (#[] : _root_.Array α))

private theorem collect_ok {α : Type} [Inhabited α] (f : Nat → Option α) (n : Nat)
    (a : _root_.Array α) (h : collect f n = some a) :
    a.size = n ∧ ∀ j, j < n → f j = some a[j]! := by
  induction n generalizing a with
  | zero =>
    have e : (#[] : _root_.Array α) = a := Option.some.inj h
    simp [← e]
  | succ n ih =>
    have e : collect f (n+1) = (match collect f n with
        | none => none
        | some b => match f n with | none => none | some x => some (b.push x)) := by
      rw [collect,List.range_succ,List.foldl_append]; rfl
    rw [e] at h
    cases hb : collect f n with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      cases hx : f n with
      | none => simp [hx] at h
      | some x =>
        simp only [hx,Option.some.injEq] at h
        subst a
        obtain ⟨len,values⟩ := ih b hb
        refine ⟨by simp [len],?_⟩
        intro j hj
        rw [getElem!_pos _ _ (by simp [len,hj]),_root_.Array.getElem_push]
        split
        · rename_i lt
          rw [values j (by omega),getElem!_pos b j lt]
        · rw [show j = n by omega,hx]

theorem expand_fields (rho : Bytes) (m : Ref) (h : expandA mlDsa87 rho = some m) :
    m.size = 8 ∧ ∀ i, i < 8 → m[i]!.size = 7 ∧
      ∀ j, j < 7 → rejNTTPoly rho i j = some (m[i]!)[j]! := by
  have eq : expandA mlDsa87 rho = collect (fun i => collect (rejNTTPoly rho i) mlDsa87.l) mlDsa87.k := by
    unfold expandA collect
    congr 1
    funext acc i
    cases acc with
    | none => rfl
    | some rows =>
      dsimp only
      split <;> rename_i e <;> (
        have hrow : collect (rejNTTPoly rho i) mlDsa87.l = _ := Eq.trans ?_ e
        · unfold collect at hrow
          rw [hrow]
        · unfold collect
          congr 1
          funext xs j
          cases xs with
          | none => rfl
          | some ys => cases h : rejNTTPoly rho i j <;> simp)
  rw [eq] at h
  obtain ⟨len,rows⟩ := collect_ok _ _ _ h
  exact ⟨len,fun i hi => collect_ok _ _ _ (rows i hi)⟩

def octet (i : Nat) : U8 := ⟨BitVec.ofNat 8 i⟩
def nonce (i j : Nat) : Nonce := Array.make 2#usize [octet j,octet i]
def index (i : Nat) := core.convert.num.FromUsizeU8.from (octet i)

private theorem octet_val (i : Nat) {n : Nat} (hi : i < n) (hn : n ≤ 256 := by decide) : (octet i).val = i := by
  change (BitVec.ofNat 8 i).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem idx (i : Nat) {n : Nat} (hi : i < n) (hn : n ≤ 256 := by decide) : (index i).val = i := by
  rw [index,core.convert.num.FromUsizeU8.from_val_eq,octet_val _ hi hn]

def entry (a : Mat) (i j : Nat) (hi : i < 8) (hj : j < 7) : NttPolynomial :=
  atIndex (atIndex a i hi) j hj

private def put (a : Mat) (i j : Nat) (hi : i < 8) (p : NttPolynomial) : Mat :=
  a.set (index i) ((atIndex a i hi).set (index j) p)

private theorem coeffs_at (a : Mat) (i j : Nat) (hi : i < 8) (hj : j < 7) :
    coeffs a (nonce i j) = ok (entry a i j hi hj, put a i j hi) := by
  have ri : (index i).val < (8#usize).val := by rw [idx _ hi]; exact hi
  have cj : (index j).val < (7#usize).val := by rw [idx _ hj]; exact hj
  have s : Array.index_usize (nonce i j) 0#usize = ok (octet j) := by
    rw [array_index_ok _ _ (by decide)]; rfl
  have r : Array.index_usize (nonce i j) 1#usize = ok (octet i) := by
    rw [array_index_ok _ _ (by decide)]; rfl
  rw [coeffs,s,bind_ok,r,bind_ok]
  simp only [lift,bind_ok]
  apply bind_step (ha_index_mut_ok a (index i) ri)
  have er : a.val[(index i).val]'(by simp [idx _ hi,hi]) = atIndex a i hi := by simp [atIndex,idx _ hi]
  simp only [er]
  apply bind_step (ha_index_mut_ok (atIndex a i hi) (index j) cj)
  simp [Mono.identity_mut,entry,atIndex,idx _ hj]; rfl

private theorem sample (rho : Slice U8) (m : Ref) (h : expandA mlDsa87 (bytes rho) = some m)
    (i j : Nat) (hi : i < 8) (hj : j < 7) (a : NttPolynomial) :
    ∃ p, RejNtt.Insts.Ml_dsaSamplingParallelSampler.sample rho (a,nonce i j) = ok p ∧
      canonicalPoly p ∧ residues p = (m[i]!)[j]! := by
  have e := ((expand_fields _ _ h).2 i hi).2 j hj
  obtain ⟨p,hp,cp,ep⟩ := Rejection.rej_ntt_poly_refines rho (octet i) (octet j) _
    (by rw [octet_val _ hi,octet_val _ hj];exact e)
  have s : Array.index_usize (nonce i j) 0#usize = ok (octet j) := by
    rw [array_index_ok _ _ (by decide)]; rfl
  have r : Array.index_usize (nonce i j) 1#usize = ok (octet i) := by
    rw [array_index_ok _ _ (by decide)]; rfl
  refine ⟨p,?_,cp,ep⟩
  simp [RejNtt.Insts.Ml_dsaSamplingParallelSampler.sample,s,r,hp,Mono.into,Mono.MonoFrom.fromVal]

def Correct (a : Mat) (m : Ref) (i j : Nat) (hi : i < 8) (hj : j < 7) :=
  canonicalPoly (entry a i j hi hj) ∧ residues (entry a i j hi hj) = (m[i]!)[j]!

private theorem run (rho : Slice U8) (m : Ref) (h : expandA mlDsa87 (bytes rho) = some m)
    (xs : List Nonce) (a : Mat)
    (valid : ∀ z ∈ xs, ∃ i j, i < 8 ∧ j < 7 ∧ z = nonce i j)
    (inv : ∀ i j hi hj, nonce i j ∈ xs ∨ Correct a m i j hi hj) :
    ∃ b, call_once_loop0_2 xs rho a = ok b ∧ ∀ i j hi hj, Correct b m i j hi hj := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a,?_,by simpa using inv⟩
    have endStep : call_once_loop0.body_2 rho [] a = ok (.done a) := by
      rw [call_once_loop0.body_2,core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator.next,
        ReleaseAdapters.nextList,bind_ok];rfl
    unfold call_once_loop0_2
    rw [loop.eq_1]; dsimp only;rw [endStep,bind_ok]
  | cons z xs ih =>
    obtain ⟨i,j,hi,hj,rfl⟩ := valid z (by simp)
    obtain ⟨p,hp,cp,ep⟩ := sample rho m h i j hi hj (entry a i j hi hj)
    let b := put a i j hi p
    have hs : call_once_loop0.body_2 rho (nonce i j :: xs) a = ok (.cont (xs,b)) := by
      rw [call_once_loop0.body_2,core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator.next,
        ReleaseAdapters.nextList,Sponge.bind_pair]
      simp [coeffs_at a i j hi hj,hp,b]
    have hb : ∀ r s hr hs, nonce r s ∈ xs ∨ Correct b m r s hr hs := by
      intro r s hr ht
      by_cases same : i = r ∧ j = s
      · obtain ⟨rfl,rfl⟩ := same
        right
        simpa only [Correct,b,put,entry,atIndex,Array.set_val_eq,idx _ hi,idx _ hj,
          List.getElem_set_self] using And.intro cp ep
      have ne : nonce r s ≠ nonce i j := by
        intro e
        have el := congrArg Array.val e
        simp [nonce] at el
        exact same ⟨by rw [← octet_val i hi,← octet_val r hr,el.2],
          by rw [← octet_val j hj,← octet_val s ht,el.1]⟩
      have prev := inv r s hr ht
      rw [List.mem_cons,or_iff_right ne] at prev
      have keep : entry b r s hr ht = entry a r s hr ht := by
        by_cases eq : i = r
        · subst r
          have d : j ≠ s := fun e => same ⟨rfl,e⟩
          simp [entry,b,put,atIndex,idx _ hi,idx _ hj,List.getElem_set_ne d]
        · simp [entry,b,put,atIndex,idx _ hi,List.getElem_set_ne eq]
      simpa only [Correct,keep] using prev
    obtain ⟨out,he,eo⟩ := ih b (fun w hw => valid w (by simp [hw])) hb
    refine ⟨out,?_,eo⟩
    unfold call_once_loop0_2 at he ⊢
    rw [loop.eq_1];dsimp only;rw [hs,bind_ok];exact he

def nonces := (List.range 8).flatMap fun i => (List.range 7).map (nonce i)

theorem matrix_nonces_eq : matrix_nonces = ok nonces := by
  unfold matrix_nonces core.iter.traits.iterator.Iterator.flat_map.default ROWS
    typenum.uint.UInt_25.Insts.TypenumMarker_traitsUnsigned.USIZE
  rfl

theorem rows_refines (rho : Slice U8) (m : Ref) (h : expandA mlDsa87 (bytes rho) = some m)
    (a : Mat) :
    ∃ b, call_once_loop0_2 nonces rho a = ok b ∧
      (∀ row ∈ b.val, ∀ p ∈ row.val, canonicalPoly p) ∧
      (b.val.map fun row => (row.val.map residues).toArray).toArray = m := by
  have valid : ∀ z ∈ nonces, ∃ i j, i < 8 ∧ j < 7 ∧ z = nonce i j := by
    intro z hz
    simp only [nonces,List.mem_flatMap,List.mem_range,List.mem_map] at hz
    obtain ⟨i,hi,j,hj,e⟩ := hz
    exact ⟨i,j,hi,hj,e.symm⟩
  obtain ⟨b,hb,eb⟩ := run rho m h nonces a valid (by
    intro i j hi hj
    left
    simp only [nonces,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨i,hi,j,hj,rfl⟩)
  obtain ⟨sz,rows⟩ := expand_fields _ _ h
  refine ⟨b,hb,?_,?_⟩
  · intro row hr p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
    exact (eb i j (by simpa using hi) (by simpa using hj)).1
  · apply _root_.Array.ext
    · simp [sz]
    intro i _ hi
    have il : i < 8 := by omega
    have len := (rows i il).1
    rw [getElem!_pos m i hi] at len
    simp only [List.getElem_toArray,List.getElem_map]
    apply _root_.Array.ext
    · simp [len]
    intro j _ hj
    have jl : j < 7 := by omega
    have e := (eb i j il jl).2
    rw [getElem!_pos m i hi,getElem!_pos m[i] j hj] at e
    simpa only [List.getElem_toArray,List.getElem_map,entry,atIndex] using e

end MlRelease.Matrix
