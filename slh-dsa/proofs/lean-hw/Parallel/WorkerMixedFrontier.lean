import Parallel.WorkerMixedSteps

open Aeneas Aeneas.Std ParallelWorkerHeap ParallelWorkerRuntime ParallelDispatchWrites
open ParallelWorkerCounterSafety
namespace ParallelPhaseOne.Mixed

def Frame.pending : Frame N n → List Key
  | .writing _ ws => ws.map Publication.key
  | _ => []

def Frame.healthy : Frame N n → Prop
  | .failed _ | .stalled .. => False
  | _ => True

def futureKeys (writes : Fin n → List (Publication N)) (cursor : Nat) :=
  ((List.ofFn (fun i => (writes i).map Publication.key)).drop cursor).flatten

def pendingKeys (writes : Fin n → List (Publication N)) (cursor : Nat) (frames : List (Frame N n)) :=
  futureKeys writes cursor ++ frames.flatMap Frame.pending

/-- Unclaimed and in-flight cells form a disjoint list of physically vacant
slots. Each successful write consumes exactly its own slot. -/
structure Frontier (writes : Fin n → List (Publication N)) (h : Shared N) (frames : List (Frame N n)) : Prop where
  healthy : ∀ f∈frames, f.healthy
  distinct : (pendingKeys writes (h.counts .phase1Next) frames).Nodup
  vacant : ∀ k∈pendingKeys writes (h.counts .phase1Next) frames, h.cells k=none

theorem Frontier.initial (writes : Fin n → List (Publication N)) (workers : Nat)
    (unique : (futureKeys writes 0).Nodup) : Frontier writes (fresh N) (List.replicate workers .claim) := by
  have empty : (List.replicate workers (Frame.claim (N:=N) (n:=n))).flatMap Frame.pending=[] := by
    induction workers with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ,Frame.pending] using ih
  exact ⟨fun _ m => List.eq_of_mem_replicate m ▸ trivial,by simpa [pendingKeys,empty,fresh,ParallelWorkerHeap.empty] using unique,fun _ _ => rfl⟩

private theorem future_step (writes : Fin n → List (Publication N)) (i : Fin n) :
    futureKeys writes i.val=(writes i).map Publication.key++futureKeys writes (i.val+1) := by
  unfold futureKeys
  rw [List.drop_eq_getElem_cons (by simpa using i.isLt : i.val<(List.ofFn (fun j => (writes j).map Publication.key)).length)]
  simp

private theorem healthy_change {l r : List (Frame N n)} {f g : Frame N n} (all : ∀ x∈l++f::r,x.healthy)
    (good : g.healthy) : ∀ x∈l++g::r,x.healthy := by
  intro x m
  rcases List.mem_append.mp m with inL|tail
  · exact all x (List.mem_append_left _ inL)
  · rcases List.mem_cons.mp tail with rfl|inR
    · exact good
    · exact all x (List.mem_append_right _ (List.mem_cons_of_mem _ inR))

theorem Frontier.claim {writes : Fin n → List (Publication N)} {h : Shared N} {l r}
    (old : Frontier writes h (l++.claim::r)) (i : Fin n) (atIndex : h.counts .phase1Next=i.val)
    (room : h.counts .phase1Next+1<2^System.Platform.numBits) :
    Frontier writes (increment h .phase1Next 1#usize) (l++.writing i (writes i)::r) := by
  have eq := future_step writes i
  have perm : (pendingKeys writes (h.counts .phase1Next) (l++.claim::r)).Perm
      (pendingKeys writes ((increment h .phase1Next 1#usize).counts .phase1Next) (l++.writing i (writes i)::r)) := by
    classical
    apply List.perm_iff_count.mpr
    intro k
    simp only [pendingKeys,increment_exact _ _ room,atIndex,eq,List.flatMap_append,List.flatMap_cons,Frame.pending,
      List.nil_append,List.count_append]
    omega
  exact ⟨healthy_change old.healthy trivial,perm.nodup_iff.mp old.distinct,fun k m => old.vacant k (perm.mem_iff.mpr m)⟩

theorem Frontier.retire {writes : Fin n → List (Publication N)} {h : Shared N} {l r}
    (old : Frontier writes h (l++.claim::r)) (exhausted : n≤h.counts .phase1Next)
    (room : h.counts .phase1Next+1<2^System.Platform.numBits) :
    Frontier writes (increment h .phase1Next 1#usize) (l++.retired::r) := by
  have exhaustedKeys (i : Nat) (far : n ≤ i) : futureKeys writes i=[] := by
    unfold futureKeys
    rw [List.drop_eq_nil_of_le (by simpa using far : (List.ofFn (fun j => (writes j).map Publication.key)).length ≤ i)]
    rfl
  have eq : pendingKeys writes ((increment h .phase1Next 1#usize).counts .phase1Next) (l++.retired::r)=
      pendingKeys writes (h.counts .phase1Next) (l++.claim::r) := by
    simp [pendingKeys,increment_exact _ _ room,exhaustedKeys _ exhausted,exhaustedKeys _ (by omega : n≤h.counts .phase1Next+1),Frame.pending]
  exact ⟨healthy_change old.healthy trivial,eq ▸ old.distinct,fun k m => old.vacant k (eq ▸ m)⟩

theorem Frontier.next_empty {writes : Fin n → List (Publication N)} {h : Shared N} {l r i w ws}
    (old : Frontier writes h (l++.writing i (w::ws)::r)) : h.cells w.key=none :=
  old.vacant _ (by simp [pendingKeys,Frame.pending])

theorem Frontier.store {writes : Fin n → List (Publication N)} {h : Shared N} {l r i w ws}
    (old : Frontier writes h (l++.writing i (w::ws)::r)) :
    Frontier writes (put w.key w.value h) (l++.writing i ws::r) := by
  have vacant := old.next_empty
  have perm : (pendingKeys writes (h.counts .phase1Next) (l++.writing i (w::ws)::r)).Perm
      (w.key::pendingKeys writes ((put w.key w.value h).counts .phase1Next) (l++.writing i ws::r)) := by
    classical
    apply List.perm_iff_count.mpr
    intro k
    simp [pendingKeys,Frame.pending,put,slot,vacant,write,List.count_append,List.count_cons]
    split <;> omega
  have sep := List.nodup_cons.mp (perm.nodup_iff.mp old.distinct)
  refine ⟨healthy_change old.healthy trivial,sep.2,?_⟩
  intro k m
  have ne : w.key≠k := fun eq => sep.1 (eq ▸ m)
  simpa [put,slot,vacant,write,ne] using old.vacant k (perm.mem_iff.mpr (List.mem_cons_of_mem _ m))

theorem Frontier.finish {writes : Fin n → List (Publication N)} {h : Shared N} {l r i}
    (old : Frontier writes h (l++.writing i []::r)) :
    Frontier writes (increment h .phase1Done 1#usize) (l++.claim::r) :=
  by
    have eq : pendingKeys writes ((increment h .phase1Done 1#usize).counts .phase1Next) (l++.claim::r) =
        pendingKeys writes (h.counts .phase1Next) (l++.writing i []::r) := by
      simp [pendingKeys,increment,Frame.pending]
    exact ⟨healthy_change old.healthy trivial,eq ▸ old.distinct,fun k m => old.vacant k (eq ▸ m)⟩

end ParallelPhaseOne.Mixed
