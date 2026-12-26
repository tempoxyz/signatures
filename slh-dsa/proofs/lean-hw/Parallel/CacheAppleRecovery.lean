import Spec.Correctness

namespace CacheopsRust.cache.parallelSign.AppleAllocator
open Spec

/-- The linked climbs select children using the current global index and
    use an unsigned right shift for both parities. -/
def RecoveryPath (p : Params) (pk : Bytes) (a : Adrs) (index height : Nat)
    (auth : Bytes) (value : Nat → Bytes) : Prop :=
  ∀ j<height, let q := index/2^j
    value (j+1)=H p pk {a with word2:=j+1,word3:=q/2}
      (if q%2=0 then value j++block p auth j else block p auth j++value j)

theorem RecoveryPath.climbs {p pk a index height auth value}
    (path : RecoveryPath p pk a index height auth value) (localIndex : Nat)
    (bits : ∀ j<height, (localIndex/2^j)%2=(index/2^j)%2) :
    value height=climb p (value 0) localIndex index auth height pk a := by
  let step := fun (s : Bytes × Nat) (j : Nat) =>
    if (localIndex/2^j)%2=0 then
      (H p pk {a with word2:=j+1,word3:=s.2/2} (s.1++block p auth j),s.2/2)
    else
      (H p pk {a with word2:=j+1,word3:=(s.2-1)/2} (block p auth j++s.1),(s.2-1)/2)
  have loop (k : Nat) (hk : k≤height) :
      (List.range k).foldl step (value 0,index)=(value k,index/2^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.foldl_append,ih (by omega)]
      simp only [List.foldl_cons,List.foldl_nil]
      have next := path k (by omega)
      have bit := bits k (by omega)
      have div : index/2^(k+1)=index/2^k/2 := by rw [Nat.pow_succ,Nat.div_div_eq_div_mul]
      simp only [step,bit,div]
      by_cases even : (index/2^k)%2=0
      · simp [even] at next ⊢
        exact next.symm
      · have parent : (index/2^k-1)/2=index/2^k/2 :=
          (show ∀ t : Nat, t%2≠0 → (t-1)/2=t/2 by omega) _ even
        simp [even,parent] at next ⊢
        exact next.symm
  exact (congrArg Prod.fst (loop height (by rfl))).symm

/-- Each packet contributes its active roots in tree order. Their low index
    bits coincide with the local FORS selection at every processed height. -/
theorem observed_fors_root (p : Params) (pk sig md : Bytes) (a : Adrs) (value : Nat → Nat → Bytes)
    (result : Bytes)
    (leaf : ∀ i<p.k, let idx := i*2^p.a+(base2b md p.a p.k)[i]!
      value i 0=F p pk {a with word2:=0,word3:=idx} (block p sig (i*(p.a+1))))
    (parents : ∀ i<p.k, RecoveryPath p pk a (i*2^p.a+(base2b md p.a p.k)[i]!) p.a
      ((sig.drop ((i*(p.a+1)+1)*p.n)).take (p.a*p.n)) (value i))
    (compress : result=T p pk {a.setTypeAndClear FORS_ROOTS with keypair:=a.keypair}
      ((List.range p.k).flatMap (fun i => value i p.a))) :
    result=forsPkFromSig p sig md pk a := by
  rw [compress]
  unfold forsPkFromSig
  congr 1
  apply Spec.flatMap_congr'
  intro i mem
  have hi := List.mem_range.mp mem
  let idx := (base2b md p.a p.k)[i]!
  have same (j : Nat) (hj : j<p.a) : (idx/2^j)%2=((i*2^p.a+idx)/2^j)%2 := by
    obtain ⟨d,e⟩ := Spec.div_split i idx j p.a hj
    rw [d,Nat.add_mod,e]
    simp
  have climbed := (parents i hi).climbs idx same
  rw [leaf i hi] at climbed
  exact climbed

theorem observed_xmss_root (p : Params) (pk sig msg : Bytes) (a : Adrs) (idx : Nat)
    (value : Nat → Bytes)
    (leaf : value 0=wotsPkFromSig p (sig.take (p.len*p.n)) msg pk
      {a.setTypeAndClear WOTS_HASH with keypair:=idx})
    (parents : RecoveryPath p pk (a.setTypeAndClear TREE) idx p.hp
      ((sig.drop (p.len*p.n)).take (p.hp*p.n)) value) :
    value p.hp=xmssPkFromSig p idx sig msg pk a := by
  have climbed := parents.climbs idx (by intros; rfl)
  rw [leaf] at climbed
  exact climbed

/-- Bytes presented to the final FORS hash, together with the physical leaf
    and parent hash results that populated those rows. -/
def ForsRecovery (p : Params) (sig md pk : Bytes) (a : Adrs) (out : Bytes) : Prop :=
  ∃ value : Nat → Nat → Bytes,
    (∀ i<p.k, value i 0=F p pk {a with word2:=0,word3:=i*2^p.a+(base2b md p.a p.k)[i]!}
      (block p sig (i*(p.a+1)))) ∧
    (∀ i<p.k, RecoveryPath p pk a (i*2^p.a+(base2b md p.a p.k)[i]!) p.a
      ((sig.drop ((i*(p.a+1)+1)*p.n)).take (p.a*p.n)) (value i)) ∧
    out=T p pk {a.setTypeAndClear FORS_ROOTS with keypair:=a.keypair}
      ((List.range p.k).flatMap (fun i => value i p.a))

theorem ForsRecovery.correct {p sig md pk a out} (run : ForsRecovery p sig md pk a out) :
    out=forsPkFromSig p sig md pk a := by
  obtain ⟨value,leaves,parents,compressed⟩ := run
  exact observed_fors_root p pk sig md a value out leaves parents compressed

/-- Start hashing the observed signature element at its message digit. The
    native recovery summary selects exactly the remaining numbered rounds. -/
def recoveryPrefix (p : Params) (pk : Bytes) (a : Adrs) (sig : Bytes) (digit : Nat) : Nat → Bytes
  | 0 => sig
  | step+1 =>
    let prior := recoveryPrefix p pk a sig digit step
    if digit≤step then F p pk {a with word3:=step} prior else prior

theorem recoveryPrefix_eq (p : Params) (pk : Bytes) (a : Adrs) (sig : Bytes) (digit steps : Nat) :
    recoveryPrefix p pk a sig digit steps = chain p sig digit (steps-digit) pk a := by
  induction steps with
  | zero => simp [recoveryPrefix,chain]
  | succ step ih =>
    by_cases live : digit≤step
    · have size : step+1-digit = (step-digit)+1 := by omega
      simp only [recoveryPrefix,ih,ite_eq_left live,size,chain,List.range_succ,List.foldl_append,
        List.foldl_cons,List.foldl_nil,Nat.add_sub_of_le live]
    · simp [recoveryPrefix,ih,live,show step-digit=0 by omega,
        show step+1-digit=0 by omega]

/-- The WOTS digest consumes the recovered endpoints in chain-ID order. -/
def XmssRecovery (p : Params) (idx : Nat) (sig msg pk : Bytes) (a : Adrs) (out : Bytes) : Prop :=
  let wa := {a.setTypeAndClear WOTS_HASH with keypair:=idx}
  let ws := sig.take (p.len*p.n)
  let digits := wotsDigits p msg
  ∃ (ends : Nat → Bytes) (value : Nat → Bytes),
    (∀ i<p.len, ends i=chain p (block p ws i) digits[i]! (p.w-1-digits[i]!) pk {wa with word2:=i}) ∧
    value 0=T p pk (wotsPkAdrs wa) ((List.range p.len).flatMap ends) ∧
    RecoveryPath p pk (a.setTypeAndClear TREE) idx p.hp ((sig.drop (p.len*p.n)).take (p.hp*p.n)) value ∧
    out=value p.hp

theorem XmssRecovery.correct {p idx sig msg pk a out} (run : XmssRecovery p idx sig msg pk a out) :
    out=xmssPkFromSig p idx sig msg pk a := by
  obtain ⟨ends,value,chains,leaf,parents,rfl⟩ := run
  apply observed_xmss_root p pk sig msg a idx value _ parents
  rw [leaf]
  unfold wotsPkFromSig
  congr 1
  apply Spec.flatMap_congr'
  exact fun i mem => chains i (List.mem_range.mp mem)

end CacheopsRust.cache.parallelSign.AppleAllocator
