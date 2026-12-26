import Parallel.WorkerWotsEntry
import Parallel.WorkerReducerPublish

open Aeneas Aeneas.Std Result ParallelWorkerHeap ParallelWorkerInterleave ParallelWorkerCounterSafety
open ParallelPhaseOne.Mixed
namespace ParallelWorkerRuntime.Wots.Entry

private theorem inPeers {H A : Type} {h dest : H} {p q : Program H A}
    (step : Step h [p] dest [q]) (left right : List (Program H A)) :
    Step h (left++p::right) dest (left++q::right) := by
  obtain ⟨f,k,rfl,rfl,rfl⟩ := step.single_view
  exact Step.atomic _ _ _ _ _

/-- Bring each released worker through its outstanding final fetch, wakeup,
and physical root read. The root and all WOTS output slots stay fixed. -/
private theorem enterAll {N len values} (s : Start N len values) (flags : List Bool)
    (left : List (Program (Shared N) Unit)) (h : Shared N) (ready : h.ready=true)
    (roots : h.cells .roots=some s.roots) (exhausted : s.jobs≤h.counts .phase1Next)
    (room : h.counts .phase1Next+flags.countP id<2^System.Platform.numBits) :
    ∃ t, Steps h (left++flags.map (fun b => if b then s.finish else s.wait)) t
      (left++List.replicate flags.length (worker N len values)) ∧
      t.cells=h.cells ∧ t.counts .phase2Next=h.counts .phase2Next := by
  induction flags generalizing left h with
  | nil => exact ⟨h,.refl,rfl,rfl⟩
  | cons late rest ih =>
    let right := rest.map (fun b => if b then s.finish else s.wait)
    let after := if late then increment h .phase1Next 1#usize else h
    have moved : Steps h (left++(if late then s.finish else s.wait)::right) after (left++s.wait::right) := by
      cases late with
      | true => exact (inPeers (s.finishStep h exhausted (by omega)) left right).single
      | false => exact .refl
    have opened := inPeers (s.waitStep after (by cases late <;> exact ready)) left right
    have loaded := inPeers (s.loadStep after (by cases late <;> exact roots)) left right
    have cap : after.counts .phase1Next+rest.countP id<2^System.Platform.numBits := by
      cases late with
      | false => simpa [after,List.countP_cons] using room
      | true =>
        simp only [after,ite_true]
        simp at room
        rw [increment_exact _ _ (by omega)];omega
    have used : s.jobs≤after.counts .phase1Next := by
      cases late with
      | false => exact exhausted
      | true =>
        simp only [after,ite_true]
        rw [increment_exact _ _ (by simp at room;omega)];omega
    obtain ⟨t,more,cells,count⟩ := ih (left++[worker N len values]) after (by cases late <;> exact ready)
      (by cases late <;> exact roots) used cap
    refine ⟨t,?_,cells.trans (by cases late <;> rfl),count.trans (by cases late <;> rfl)⟩
    simpa only [Steps,List.map_cons,List.length_cons,List.replicate_succ,List.append_assoc,List.singleton_append,right] using
      ((moved.follow opened).follow loaded).trans (by simpa [Steps,right] using more)

private theorem signThrough {N len : Usize} (values : Usize → Bytes) (left right : List (Program (Shared N) Unit))
    (h : Shared N) (fits : max len.val (h.counts .phase2Next)+1<2^System.Platform.numBits)
    (fresh : ∀ j, h.counts .phase2Next≤j → j<len.val → h.cells (.wotsSigs j)=none) :
    ∃ t, Steps h (left++worker N len values::right) t (left++pure ()::right) ∧
      t.counts .phase2Next=max len.val (h.counts .phase2Next)+1 := by
  let j := oldTicket h .phase2Next
  let next := increment h .phase2Next 1#usize
  have val : j.val=h.counts .phase2Next := current_ticket h _ (by omega)
  have adv : next.counts .phase2Next=h.counts .phase2Next+1 := ParallelPhaseOne.Mixed.increment_exact _ _ (by omega)
  have turn : Step h (left++worker N len values::right) next
      (left++(if j.val<len.val then saving N len values j else pure ())::right) := by
    conv => arg 2;rw [unfold_worker]
    exact Step.atomic _ _ _ _ _
  by_cases live : j.val<len.val
  · rw [ite_eq_left live] at turn
    let written := (slot N (.wotsSigs j.val)).write (values j) next
    have empty : next.cells (.wotsSigs j.val)=none := fresh _ val.ge live
    have store : Step next (left++saving N len values j::right) written (left++worker N len values::right) := by
      unfold saving
      have step := Step.atomic next left right
        (fun s => if (s.cells (.wotsSigs j.val)).isNone then (slot N (.wotsSigs j.val)).write (values j) s else s)
        (fun s => if (s.cells (.wotsSigs j.val)).isNone then worker N len values else liftResult (fail .panic))
      simpa only [empty,Option.isNone_none,ite_true] using step
    have count : written.counts .phase2Next=h.counts .phase2Next+1 := adv
    obtain ⟨t,more,amount⟩ := signThrough (len:=len) values left right written (by rw [count];omega) (by
      intro i lo hi
      have ne : (Key.wotsSigs j.val)≠Key.wotsSigs i := by intro eq;cases eq;omega
      change ((write next.toHeap (.wotsSigs j.val) (values j)).cells (.wotsSigs i))=none
      simpa only [write,dite_eq_right ne,next,increment] using fresh i (by omega) hi)
    exact ⟨t,(turn.single.follow store).trans more,by omega⟩
  · rw [ite_eq_right live] at turn
    exact ⟨next,turn.single,by omega⟩
termination_by len.val-h.counts .phase2Next
decreasing_by
  change len.val-written.counts .phase2Next < len.val-h.counts .phase2Next
  omega

/-- Fully drain the WOTS queue, then let every remaining participant take
its own out-of-range exit ticket. -/
private theorem signAll {N len : Usize} (values : Usize → Bytes) (n : Nat) (left : List (Program (Shared N) Unit))
    (h : Shared N) (fits : max len.val (h.counts .phase2Next)+n<2^System.Platform.numBits)
    (fresh : ∀ j, h.counts .phase2Next≤j → j<len.val → h.cells (.wotsSigs j)=none) :
    ∃ t, Steps h (left++List.replicate n (worker N len values)) t (left++List.replicate n (pure ())) := by
  induction n generalizing left h with
  | zero => exact ⟨h,.refl⟩
  | succ n ih =>
    obtain ⟨t,one,count⟩ := signThrough values left (List.replicate n _) h (by omega) fresh
    obtain ⟨u,rest⟩ := ih (left++[pure ()]) t (by omega) (by intro j l b;omega)
    exact ⟨u,one.trans (by simpa [Steps,List.replicate_succ] using rest)⟩

theorem Start.complete {N len values} (s : Start N len values) (flags : List Bool) (h : Shared N)
    (ready : h.ready=true) (roots : h.cells .roots=some s.roots) (exhausted : s.jobs≤h.counts .phase1Next)
    (room1 : h.counts .phase1Next+flags.countP id<2^System.Platform.numBits)
    (room2 : len.val+flags.length<2^System.Platform.numBits)
    (zero : h.counts .phase2Next=0) (fresh : ∀ j,h.cells (.wotsSigs j)=none) :
    ∃ final, Steps h (flags.map (fun b => if b then s.finish else s.wait)) final (List.replicate flags.length (pure ())) := by
  obtain ⟨t,entered,cells,count⟩ := enterAll s flags [] h ready roots exhausted room1
  obtain ⟨dest,signed⟩ := signAll values flags.length [] t (by rw [count,zero];simpa using room2)
    (fun i _ _ => (congrFun cells _).trans (fresh i))
  exact ⟨dest,entered.trans signed⟩

end ParallelWorkerRuntime.Wots.Entry

namespace ParallelReducerPeers
open ParallelWorkerRuntime ParallelDispatchWrites ParallelPhaseOne

/-- Schedule the unique reducer while the other workers keep their positions. -/
theorem leader_turn (p : Plan N J) (next : Bool → Program (Shared N) Unit)
    (rs : List Role) (one : rs.count .leader=1) {h t : Shared N} {before after}
    (step : Step h [before] t [after]) :
    Step h (rs.map (Role.code p next before)) t (rs.map (Role.code p next after)) := by
  have mem : Role.leader∈rs := List.count_pos_iff.mp (by omega)
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  subst rs
  have clean : .leader ∉ l ∧ .leader ∉ r := by
    simp [List.count_append] at one
    simp only [←List.count_eq_zero];omega
  rw [List.map_append,List.map_append,List.map_cons,List.map_cons,←no_leader next before after l clean.1,
    ←no_leader next before after r clean.2]
  obtain ⟨f,k,rfl,rfl,rfl⟩ := step.single_view
  exact Step.atomic _ _ _ _ _

theorem perform_stores (p : Plan N J) (next : Bool → Program (Shared N) Unit) (tail : Program (Shared N) Unit)
    (rows : List (Publication N)) {roles} {h : Shared N} (valid : Valid p h roles)
    (distinct : (rows.map Publication.key).Nodup) (free : ∀ w∈rows,h.cells w.key=none) :
    ∃ mid, Steps h (roles.map (Role.code p next (stores rows tail))) mid (roles.map (Role.code p next tail)) ∧
      Valid p mid roles ∧ Changed h mid rows := by
  induction rows generalizing h with
  | nil => exact ⟨h,.refl,valid,Changed.initial _⟩
  | cons w ws ih =>
    have vacant := free w List.mem_cons_self
    have sep := List.nodup_cons.mp distinct
    let t := put w.key w.value h
    have ok : Valid p t roles := by
      simp [t,put,slot,vacant];exact ⟨valid.unique,valid.waiting,valid.used,valid.space⟩
    have step := leader_turn p next roles valid.unique (show Step h [store w (stores ws tail)] t [stores ws tail] from Step.atomic _ [] [] _ _)
    obtain ⟨mid,rest,still,installed⟩ := ih ok sep.2 (by
      intro v mem
      have ne : w.key≠v.key := fun eq => sep.1 (eq ▸ List.mem_map_of_mem mem)
      simpa [t,put,slot,vacant,write,ne] using free v (List.mem_cons_of_mem w mem))
    exact ⟨mid,step.single.trans rest,still,installed.prepend w vacant⟩

theorem perform_release (p : Plan N J) (next : Bool → Program (Shared N) Unit) {roles} {h : Shared N}
    (valid : Valid p h roles) :
    Step h (roles.map (Role.code p next (releasing p next))) {h with ready := true}
      ((roles.map Role.needsFetch).map (fun b => if b then throughWait p.worker next else afterWait next)) := by
  have step := leader_turn p next roles valid.unique (publish_step h (fun _ => throughWait p.worker next) [] [])
  rw [List.map_map]
  have codes : (fun b => if b then throughWait p.worker next else afterWait next) ∘ Role.needsFetch=Role.code p next (throughWait p.worker next) := by
    funext role;cases role <;> rfl
  rw [codes];exact step

end ParallelReducerPeers
