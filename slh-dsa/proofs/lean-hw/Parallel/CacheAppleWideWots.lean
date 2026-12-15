import Parallel.CacheAppleRecovery
import Parallel.CacheAppleWotsScatter
import Armwide.WotsRefill

namespace CacheopsRust.cache.parallelSign.AppleAllocator
open Spec slhdsa.Armwide.WotsRefill

private theorem digit_le (v : p.Valid) (msg : Bytes) (i : Nat) (h : i<p.len) :
    (wotsDigits p msg)[i]!≤15 := by
  have small := wotsDigits_lt p msg i h
  rw [Params.w,v.lgw_eq] at small
  omega

/-- The fused schedule consumes the descending work order. Endpoint writes
    can retire in a different order; each write names its original chain. -/
def WideSign (p : Params) (msg sk pk : Bytes) (a : Adrs) (out : Bytes) : Prop :=
  ∃ (jobs writes : List Nat) (s : SignatureBuffer) (before : Nat → BitVec 8),
    jobs.Perm (List.range p.len) ∧ writes.Perm (List.range p.len) ∧
    s.valid ∧ s.header.length=p.len*p.n ∧
    s.memory=writes.foldl (writeEndpoint s.header.pointer p.n
      (signFusedFull p pk sk a (fun i => (wotsDigits p msg)[i]!) jobs)) before ∧ out=s.readback

theorem WideSign.scatter (v : p.Valid) (run : WideSign p msg sk pk a out) :
    ScatteredWots p msg sk pk a out := by
  obtain ⟨jobs,writes,s,before,order,coverage,valid,size,memory,rfl⟩ := run
  refine ⟨writes,s,before,_,coverage,valid,size,?_,memory,rfl⟩
  apply sign_fused_scheduler_eq_fips
  · exact digit_le v msg
  · exact order.nodup_iff.mpr List.nodup_range
  · intro i
    exact order.mem_iff.trans List.mem_range

/-- Work with nonzero remaining length is queued; the initial digit-15
    copies and retired lanes together populate the WOTS public-key input. -/
def WideXmss (p : Params) (idx : Nat) (sig msg pk : Bytes) (a : Adrs) (out : Bytes) : Prop :=
  let wa := {a.setTypeAndClear WOTS_HASH with keypair:=idx}
  let ds := fun i => (wotsDigits p msg)[i]!
  let atChain := block p (sig.take (p.len*p.n))
  ∃ (jobs : List Nat) (value : Nat → Bytes),
    jobs.Nodup ∧ (∀ i, i∈jobs ↔ i<p.len ∧ ds i<15) ∧
    value 0=T p pk (wotsPkAdrs wa) ((List.range p.len).flatMap (recoverFull p pk wa atChain ds jobs)) ∧
    RecoveryPath p pk (a.setTypeAndClear TREE) idx p.hp ((sig.drop (p.len*p.n)).take (p.hp*p.n)) value ∧
    out=value p.hp

theorem WideXmss.recovery (v : p.Valid) (run : WideXmss p idx sig msg pk a out) :
    XmssRecovery p idx sig msg pk a out := by
  obtain ⟨jobs,value,nd,mem,leaf,parents,last⟩ := run
  refine ⟨_,value,?_,leaf,parents,last⟩
  have hw : p.w=16 := by simp [Params.w,v.lgw_eq]
  intro i hi
  rw [hw]
  exact recover_scheduler_eq_fips _ _ _ _ _ _ jobs (digit_le v msg) nd mem i hi

end CacheopsRust.cache.parallelSign.AppleAllocator
