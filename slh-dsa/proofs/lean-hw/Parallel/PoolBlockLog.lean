import Parallel.PoolMirClock

namespace ParallelPool.Lease

/-- Decode the event at an edge of the extracted control graph. A missing
edge has no label. The certificate rejects conflicting labels on the same
source and destination. -/
def edgeLabel (src dest : Nat) : List (Nat × α × Nat) → Option α
  | [] => none
  | (pc,a,target)::rest =>
    if pc = src ∧ target = dest then some a else edgeLabel src dest rest

def labelsExact [DecidableEq α] (graph : List (Nat × α × Nat)) : Bool :=
  graph.all fun (pc,a,dest) => decide (edgeLabel pc dest graph = some a)

theorem label_of_edge [DecidableEq α] {graph : List (Nat × α × Nat)} (checked : labelsExact graph = true)
    (edge : (pc,a,dest) ∈ graph) : edgeLabel pc dest graph = some a := by
  simpa [labelsExact,List.all_eq_true] using (List.all_eq_true.mp checked _ edge)

namespace Worker

abbrev BlockLog (n : Nat) := Nat → Option (Fin n × Nat)

def BlockLog.pc (blocks : BlockLog n) : Nat → Fin n → Nat
  | 0 => fun _ => 0
  | u+1 => fun w => match blocks u with
    | none => blocks.pc u w
    | some (actor,dest) => if w = actor then dest else blocks.pc u w

def BlockLog.decode (blocks : BlockLog n) (graph : List Edge) : MirLog n := fun t => do
  let (w,dest) ← blocks t
  let a ← edgeLabel (blocks.pc t w) dest graph
  return (w,a,dest)

def BlockLog.Follows (blocks : BlockLog n) (graph : List Edge) : Prop :=
  ∀ u w dest, blocks u = some (w,dest) → ∃ a, (blocks.pc u w,a,dest) ∈ graph

theorem BlockLog.decoded_pc (blocks : BlockLog n) (path : blocks.Follows graph)
    (checked : labelsExact graph = true) (t : Nat) (w : Fin n) :
    (blocks.decode graph).pc t w = blocks.pc t w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases eq : blocks t with
    | none => simpa [BlockLog.decode,MirLog.pc,BlockLog.pc,eq] using ih
    | some pair =>
      obtain ⟨actor,dest⟩ := pair
      obtain ⟨a,edge⟩ := path t actor dest eq
      simp [BlockLog.decode,MirLog.pc,BlockLog.pc,eq,label_of_edge checked edge,ih]

theorem BlockLog.decoded_path (blocks : BlockLog n) (path : blocks.Follows graph)
    (checked : labelsExact graph = true) : (blocks.decode graph).Follows graph := by
  intro t w a dest event
  cases eq : blocks t with
  | none => simp [BlockLog.decode,eq] at event
  | some pair =>
    obtain ⟨actor,target⟩ := pair
    obtain ⟨label,edge⟩ := path t actor target eq
    simp [BlockLog.decode,eq,label_of_edge checked edge] at event
    obtain ⟨rfl,rfl,rfl⟩ := event
    simpa [blocks.decoded_pc path checked] using edge

def MirLog.blocks (log : MirLog n) : BlockLog n := fun t =>
  (log t).map fun (w,_,dest) => (w,dest)

theorem MirLog.erase_pc (log : MirLog n) (t : Nat) (w : Fin n) :
    log.blocks.pc t w = log.pc t w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases eq : log t with
    | none => simpa [MirLog.blocks,BlockLog.pc,MirLog.pc,eq] using ih
    | some ev =>
      obtain ⟨actor,a,dest⟩ := ev
      simp [MirLog.blocks,BlockLog.pc,MirLog.pc,eq,ih]

theorem MirLog.decode_blocks (log : MirLog n) (path : log.Follows graph)
    (checked : labelsExact graph = true) : log.blocks.decode graph = log := by
  funext t
  cases eq : log t with
  | none => simp [BlockLog.decode,MirLog.blocks,eq]
  | some ev =>
    obtain ⟨w,a,dest⟩ := ev
    have found := label_of_edge checked (path t w a dest eq)
    simp [BlockLog.decode,MirLog.blocks,eq,log.erase_pc,found]

end Worker
namespace Caller

abbrev BlockLog := Nat → Option Nat

def BlockLog.pc (blocks : BlockLog) (start : Nat) : Nat → Nat
  | 0 => start
  | u+1 => (blocks u).getD (blocks.pc start u)

def BlockLog.decode (blocks : BlockLog) (graph : List Edge) (start : Nat) : MirLog := fun t => do
  let dest ← blocks t
  let a ← edgeLabel (blocks.pc start t) dest graph
  return (a,dest)

def BlockLog.Follows (blocks : BlockLog) (graph : List Edge) (start : Nat) : Prop :=
  ∀ t dest, blocks t = some dest → ∃ a, (blocks.pc start t,a,dest) ∈ graph

theorem BlockLog.decoded_pc (blocks : BlockLog) (path : blocks.Follows graph start)
    (checked : labelsExact graph = true) (t : Nat) :
    ((blocks.decode graph start).state start t).1 = blocks.pc start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases eq : blocks t with
    | none => simpa [MirLog.state,BlockLog.pc,BlockLog.decode,eq] using ih
    | some dest =>
      obtain ⟨a,edge⟩ := path t dest eq
      simp [MirLog.state,BlockLog.pc,BlockLog.decode,eq,label_of_edge checked edge]

theorem BlockLog.decoded_path (blocks : BlockLog) (path : blocks.Follows graph start)
    (checked : labelsExact graph = true) {t a dest}
    (event : blocks.decode graph start t = some (a,dest)) :
    (((blocks.decode graph start).state start t).1,a,dest) ∈ graph := by
  cases eq : blocks t with
  | none => simp [BlockLog.decode,eq] at event
  | some target =>
    obtain ⟨label,edge⟩ := path t target eq
    simp [BlockLog.decode,eq,label_of_edge checked edge] at event
    obtain ⟨rfl,rfl⟩ := event
    simpa [blocks.decoded_pc path checked] using edge

def MirLog.blocks (log : MirLog) : BlockLog := fun t => (log t).map Prod.snd

theorem MirLog.erase_pc (log : MirLog) (start t : Nat) :
    log.blocks.pc start t = (log.state start t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases eq : log t with
    | none => simpa [MirLog.blocks,BlockLog.pc,MirLog.state,eq] using ih
    | some ev =>
      obtain ⟨a,dest⟩ := ev
      simp [MirLog.blocks,BlockLog.pc,MirLog.state,eq]

theorem MirLog.decode_blocks (log : MirLog) (start : Nat) (graph : List Edge)
    (path : ∀ t a dest, log t = some (a,dest) → ((log.state start t).1,a,dest) ∈ graph)
    (checked : labelsExact graph = true) : log.blocks.decode graph start = log := by
  funext t
  cases eq : log t with
  | none => simp [BlockLog.decode,MirLog.blocks,eq]
  | some ev =>
    obtain ⟨a,dest⟩ := ev
    have found := label_of_edge checked (path t a dest eq)
    simp [BlockLog.decode,MirLog.blocks,eq,log.erase_pc,found]

end Caller
end ParallelPool.Lease
