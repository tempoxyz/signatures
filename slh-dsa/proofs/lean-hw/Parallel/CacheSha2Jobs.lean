import Parallel.CacheSha2Queue

open Aeneas Aeneas.Std Result
namespace CacheopsRust.cache.parallelSign.sha2Plan
open slhdsa ParallelScalarFors

/-- The semantic inputs carried by a ticket after the unstable sort. -/
def Eligible (hp active a cut : Nat) (digits : Slice U32) : View → Prop
  | .xmss _ j h slot => j<active ∧ h<hp ∧ slot=j*hp+h
  | .small _ t digit stop => t<digits.length ∧ digit=digits.val[t]!.val ∧ stop=cut
  | .node _ h idx slot => ∃ t<digits.length, cut≤h ∧ h<a ∧
      idx=sibling t a h digits.val[t]!.val ∧ slot=t*(a+1)+1+h

private theorem mem_high {a t digit start n : Nat} {v : View}
    (inside : v ∈ highPrefix a t digit start n) :
    ∃ h, start≤h ∧ h<start+n ∧ v=highRow a t digit h := by
  induction n with
  | zero => simp [highPrefix] at inside
  | succ n ih =>
    simp only [highPrefix,List.mem_append,List.mem_singleton] at inside
    rcases inside with earlier | rfl
    · obtain ⟨h,lo,hi,rfl⟩ := ih earlier
      exact ⟨h,lo,by omega,rfl⟩
    · exact ⟨start+n,by omega,by omega,rfl⟩

theorem sorted_ticket {hp active a cut : Nat} {digits : Slice U32}
    {jobs sorted : List (U64 × Job)} (split : cut≤a)
    (entries : jobs.map view=(plan.rows hp active).map ofEntry ++ forestPrefix a cut digits digits.length)
    (perm : sorted.Perm jobs) {job} (inside : job ∈ sorted) :
    Eligible hp active a cut digits (view job) := by
  have member := List.mem_map_of_mem (f:=view) (perm.mem_iff.mp inside)
  rw [entries,List.mem_append] at member
  rcases member with xmss | fors
  · obtain ⟨⟨w,j,h,s⟩,row,eq⟩ := List.mem_map.mp xmss
    rw [←eq]
    obtain ⟨depth,height,slot,_⟩ := plan.row_member.mp row
    exact ⟨depth,height,slot⟩
  · obtain ⟨t,live,ticket⟩ := List.mem_flatMap.mp fors
    have bound := List.mem_range.mp live
    rcases List.mem_cons.mp ticket with eq | high
    · rw [eq]
      exact ⟨bound,rfl,rfl⟩
    · obtain ⟨h,lo,hi,eq⟩ := mem_high high
      rw [eq]
      exact ⟨t,bound,lo,by omega,rfl,rfl⟩

end CacheopsRust.cache.parallelSign.sha2Plan
