import Parallel.CacheAppleSignatureBuffer
import Spec.Correctness
import Cachepath.WotsLanes
import Shakebatch.LinkedOrder

namespace CacheopsRust.cache.parallelSign.AppleAllocator
open Spec

/-- Store an endpoint at its original chain index in a live signature allocation. -/
def writeEndpoint (ptr width : Nat) (value : Nat → Bytes) (mem : Nat → BitVec 8) (id address : Nat) :=
  if ptr≤address ∧ (address-ptr)/width=id then (value id)[(address-ptr)%width]! else mem address

private theorem scatter_lookup (ptr n id b : Nat) (pos : 0<n) (small : b<n) (order : List Nat)
    (value : Nat → Bytes) (mem : Nat → BitVec 8) :
    order.foldl (writeEndpoint ptr n value) mem (ptr+id*n+b) =
      if id∈order then (value id)[b]! else mem (ptr+id*n+b) := by
  induction order generalizing mem with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons,ih]
    have d : (id*n+b)/n=id := by rw [Nat.mul_comm id n,Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero]
    have m : (id*n+b)%n=b := by simp [Nat.mod_eq_of_lt small]
    have atByte : writeEndpoint ptr n value mem j (ptr+id*n+b) =
        if id=j then (value id)[b]! else mem (ptr+id*n+b) := by
      unfold writeEndpoint
      simp only [Nat.add_assoc,Nat.le_add_right,Nat.add_sub_cancel_left,d,m,true_and]
      split <;> simp_all
    rw [atByte]
    by_cases h : id∈rest <;> by_cases eq : id=j <;> simp_all

/-- The order comes from the histogram scatter. Only the active lanes write.
    Each destination is initialized by its own endpoint before vector return. -/
theorem wots_scatter_readback (p : Params) (hv : p.Valid) (m sk pk : Bytes) (a : Adrs)
    (order : List Nat) (perm : order.Perm (List.range p.len))
    (s : SignatureBuffer) (valid : s.valid) (size : s.header.length=p.len*p.n)
    (initial : Nat → BitVec 8) (value : Nat → Bytes)
    (chainValue : ∀ id<p.len, value id =
      chain p (PRF p pk sk { wotsSkAdrs a with word2:=id }) 0 (wotsDigits p m)[id]! pk {a with word2:=id})
    (stores : s.memory=order.foldl (writeEndpoint s.header.pointer p.n value) initial) :
    s.readback=wotsSign p m sk pk a := by
  let f := fun i => chain p (PRF p pk sk { wotsSkAdrs a with word2:=i }) 0
    (wotsDigits p m)[i]! pk {a with word2:=i}
  have width (i : Nat) : (f i).length=p.n := chain_length _ hv _ (PRF_length _ hv ..) ..
  have length := length_flatMap_const f p.n width p.len
  have pos : 0<p.n := by rcases hv.n_cases with h|h|h <;> omega
  change s.readback=(List.range p.len).flatMap f
  apply List.ext_getElem (by simp [SignatureBuffer.readback,size,length])
  intro i hi hi'
  have bound : i<p.len*p.n := by simpa [SignatureBuffer.readback,size] using hi
  let id := i/p.n
  let b := i%p.n
  have idx : id<p.len := (Nat.div_lt_iff_lt_mul pos).mpr bound
  have byte : b<p.n := Nat.mod_lt _ pos
  have split : id*p.n+b=i := by simpa [id,b,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i p.n
  have member : id∈order := perm.mem_iff.mpr (List.mem_range.mpr idx)
  have stored := scatter_lookup s.header.pointer p.n id b pos byte order value initial
  rw [if_pos member, chainValue id idx, Nat.add_assoc,split,← stores] at stored
  have cap := valid.2.2.2
  have sz := valid.2.1
  have nowrap : (s.header.pointer+i)%2^64=s.header.pointer+i := Nat.mod_eq_of_lt (by omega)
  simp only [SignatureBuffer.readback,List.getElem_map,List.getElem_range,← BitVec.ofNat_add,
    BitVec.toNat_ofNat,nowrap]
  rw [stored]
  have piece := flatMap_piece f p.n width p.len id b 1 idx (by omega)
  have first := congrArg (fun l : Bytes => l[0]!) piece
  rw [← getElem!_pos _ i hi']
  change (f id)[b]! = ((List.range p.len).flatMap f)[i]!
  simpa [split,List.getElem!_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop] using first.symm

/-- Observable return of an ordered WOTS driver, parameterized by the
    local secret-generation and chain results consumed by its scatter. -/
def ScatteredWots (p : Params) (m sk pk : Bytes) (a : Adrs) (result : Bytes) : Prop :=
  ∃ (order : List Nat) (s : SignatureBuffer) (initial : Nat → BitVec 8) (value : Nat → Bytes),
    order.Perm (List.range p.len) ∧ s.valid ∧ s.header.length=p.len*p.n ∧
    (∀ id<p.len, value id = chain p (PRF p pk sk { wotsSkAdrs a with word2:=id })
      0 (wotsDigits p m)[id]! pk {a with word2:=id}) ∧
    s.memory=order.foldl (writeEndpoint s.header.pointer p.n value) initial ∧ result=s.readback

/-- Build the caller's WOTS witness from the active chain-order table and the
    signature allocation observed after the driver scattered all endpoints. -/
theorem ScatteredWots.of_linked_order (p : Params) (m sk pk : Bytes) (a : Adrs)
    (digits : List Aeneas.Std.U32) (count : digits.length = p.len)
    (order : List Nat) (length : order.length = digits.length)
    (writes : ∀ i < digits.length, order[slhdsa.ShakeBatch.WotsOrder.linkedSlot digits i]! = i)
    (s : SignatureBuffer) (valid : s.valid) (size : s.header.length = p.len*p.n)
    (initial : Nat → BitVec 8) (value : Nat → Bytes)
    (chains : ∀ id<p.len, value id = chain p (PRF p pk sk {wotsSkAdrs a with word2:=id})
      0 (wotsDigits p m)[id]! pk {a with word2:=id})
    (stores : s.memory = order.foldl (writeEndpoint s.header.pointer p.n value) initial) :
    ScatteredWots p m sk pk a s.readback := by
  have perm := slhdsa.ShakeBatch.WotsOrder.linkedOrder_perm digits order length writes
  exact ⟨order, s, initial, value, count ▸ perm, valid, size, chains, stores, rfl⟩

theorem ScatteredWots.correct (hv : p.Valid) (call : ScatteredWots p m sk pk a result) :
    result=wotsSign p m sk pk a := by
  obtain ⟨order,s,initial,value,perm,valid,size,chains,stores,rfl⟩ := call
  exact wots_scatter_readback p hv m sk pk a order perm s valid size initial value chains stores

/-- The signer checker keeps the unconditionally hashed prefix and separately
    selects the last prefix whose round was enabled by the message digit. -/
def selectedPrefix (p : Params) (pk : Bytes) (a : Adrs) (seed : Bytes) (digit : Nat) :
    Nat → Bytes × Bytes
  | 0 => (seed, seed)
  | step+1 =>
    let prior := selectedPrefix p pk a seed digit step
    let next := F p pk {a with word3:=step} prior.1
    (next, if step<digit then next else prior.2)

theorem selectedPrefix_eq (p : Params) (pk : Bytes) (a : Adrs) (seed : Bytes) (digit steps : Nat) :
    selectedPrefix p pk a seed digit steps =
      (chain p seed 0 steps pk a, chain p seed 0 (min steps digit) pk a) := by
  induction steps with
  | zero => simp [selectedPrefix,chain]
  | succ step ih =>
    have next : chain p seed 0 (step+1) pk a =
        F p pk {a with word3:=step} (chain p seed 0 step pk a) := by
      simp [chain,List.range_succ]
    simp only [selectedPrefix,ih,← next]
    by_cases live : step<digit
    · simp [live,Nat.min_eq_left (by omega : step+1≤digit)]
    · simp [live,Nat.min_eq_right (by omega : digit≤step),
        Nat.min_eq_right (by omega : digit≤step+1)]

theorem selectedPrefix_endpoint (p : Params) (pk : Bytes) (a : Adrs) (seed : Bytes)
    (digit : Nat) (bounded : digit≤15) :
    (selectedPrefix p pk a seed digit 15).2 = chain p seed 0 digit pk a := by
  rw [selectedPrefix_eq,Nat.min_eq_right bounded]

/-- A packed invocation finishes at the first round in which every lane is
    exhausted. Its digest already has the right value when a lane goes idle,
    including the repeated chain IDs in a short final batch. -/
theorem packed_wots_batch (p : Params) (valid : p.Valid) (msg sk pk : Bytes) (a : Adrs)
    (ids : Fin 8 → Nat) (bounds : ∀ i, ids i<p.len) :
    let ds := wotsDigits p msg
    let seed := fun i => PRF p pk sk {wotsSkAdrs a with word2:=ids i}
    let step := fun i t => WotsLanes.rounds p pk {a with word2:=ids i} 0 ds[ids i]! (seed i) t
    ∃ k≤15, (∀ i, step i k = (ds[ids i]!,
      chain p (seed i) 0 ds[ids i]! pk {a with word2:=ids i})) ∧
      ∀ t<k, ∃ i, (step i t).1<ds[ids i]! := by
  intro ds seed step
  have small (i : Fin 8) : ds[ids i]!≤15 := by
    have h := wotsDigits_lt p msg (ids i) (bounds i)
    change ds[ids i]! < p.w at h
    rw [Params.w,valid.lgw_eq] at h
    omega
  obtain ⟨k,hk,done,earlier⟩ := WotsLanes.loop_termination (fun _ : Fin 8 => 0)
    (fun i => ds[ids i]!) (fun i => ⟨Nat.zero_le _,small i⟩)
  refine ⟨k,hk,?_,?_⟩
  · intro i
    have h := done i
    simp only [Nat.sub_zero,Nat.zero_add] at h
    simp only [step,WotsLanes.tracked_lane _ _ _ _ _ (Nat.zero_le _),Nat.sub_zero,Nat.zero_add,h]
  · intro t ht
    obtain ⟨i,hi⟩ := earlier t ht
    exact ⟨i,by simpa [step,WotsLanes.tracked_lane] using hi⟩

end CacheopsRust.cache.parallelSign.AppleAllocator
