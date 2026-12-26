namespace slhdsa.LinkedWorkerCut

/-- A vertex label retains the instruction/block identity above bit zero.
Odd labels are on the unpermitted side of the supplied cut. -/
structure Edge where
  src : Nat
  dst : Nat
  grant : Bool

def preserves (e : Edge) : Bool := e.src%2==1 || e.grant || e.dst%2==0

inductive WithoutGrant (edges : List Edge) : Nat → Nat → Prop where
  | refl (v) : WithoutGrant edges v v
  | step {u v} (p : WithoutGrant edges u v) (e : Edge) (member : e ∈ edges)
      (source : e.src=v) (denied : e.grant=false) : WithoutGrant edges u e.dst

/-- Applies to walks of arbitrary length, including repeated spin/park loops. -/
theorem must_cross (edges : List Edge) (checked : edges.all preserves=true)
    {entry target : Nat} (start : entry%2=0) (finish : target%2=1) :
    ¬ WithoutGrant edges entry target := by
  intro walk
  have invariant {u v} (w : WithoutGrant edges u v) (h : u%2=0) : v%2=0 := by
    induction w with
    | refl => exact h
    | step p e mem src denied ih =>
      have pass := List.all_eq_true.mp checked e mem
      have left : e.src%2=0 := src ▸ ih
      simpa [preserves,left,denied] using pass
  have := invariant walk start
  omega
/-- Number of times an instruction has executed in a finite control-flow prefix.
    The count advances when the edge leaves the instruction. -/
inductive Counted (edges : List (Nat × Nat)) (site entry : Nat) : Nat → Nat → Prop where
  | start : Counted edges site entry entry 0
  | step (prior : Counted edges site entry pc count) (edge : (pc,dest) ∈ edges) :
      Counted edges site entry dest (count + (if pc=site then 1 else 0))

def countCertificate (edges states : List (Nat × Nat)) (site entry : Nat) : Bool :=
  states.contains (entry,0) && states.all (fun s => decide (s.2 ≤ 1) &&
    edges.all (fun e => e.1 != s.1 || states.contains (e.2,s.2 + (if e.1=site then 1 else 0))))

theorem counted_at_most_once (valid : countCertificate edges states site entry = true)
    (run : Counted edges site entry pc count) : (pc,count) ∈ states ∧ count ≤ 1 := by
  simp only [countCertificate,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    decide_eq_true_eq,Bool.or_eq_true] at valid
  have member : (pc,count) ∈ states := by
    induction run with
    | start => exact valid.1
    | step _ edge ih => simpa using (valid.2 _ ih).2 _ edge
  exact ⟨member,(valid.2 _ member).1⟩

end slhdsa.LinkedWorkerCut
