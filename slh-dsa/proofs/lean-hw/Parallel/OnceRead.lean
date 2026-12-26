import Parallel.SignJoinProgram

namespace ParallelOnceRead
open Aeneas Aeneas.Std Result

/-- Offsets are relative to the same live allocation. An absent reference is
represented separately from a pointer to byte zero of that allocation. -/
structure Layout where
  flag : Nat
  flagBytes : Nat
  payload : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def Layout.separate (l : Layout) : Prop :=
  l.flag+l.flagBytes≤l.payload ∨ l.payload+l.bytes≤l.flag

instance (l : Layout) : Decidable l.separate := by unfold Layout.separate; infer_instance

/-- The selected address after the acquire load, zero comparison, and select. -/
def getRef (l : Layout) (loadFlag : Nat → Nat) : Option Nat :=
  if loadFlag l.flag=0 then some l.payload else none

theorem get_empty (l : Layout) (flag : Nat → Nat) (empty : flag l.flag=3) :
    getRef l flag=none := by simp [getRef,empty]

/-- A successful acquire returning the complete state exposes the payload at
the same offset used by the initializing copy. The caller supplies the
synchronized memory observation. -/
theorem get_complete {α : Type} (l : Layout) (flag : Nat → Nat) (memory : Nat → α)
    (value : α) (complete : flag l.flag=0) (copied : memory l.payload=value) :
    ok ((getRef l flag).map memory) = slhdsa.ParallelSignJoin.readCell (some value) := by
  simp [getRef,complete,copied,slhdsa.ParallelSignJoin.readCell]

theorem other_state (l : Layout) (flag : Nat → Nat) (incomplete : flag l.flag≠0) :
    getRef l flag=none := by simp [getRef,incomplete]

/-- The ABI passes an owned option as one tag byte followed by the digest.
A complete option interval inside the caller frame is disjoint from a
publication cell whose allocation is disjoint from that frame. -/
theorem stack_option_disjoint (frame frameBytes optionOffset digestBytes cell cellBytes : Nat)
    (inside : optionOffset+1+digestBytes≤frameBytes)
    (apart : frame+frameBytes≤cell ∨ cell+cellBytes≤frame) :
    frame+optionOffset+1+digestBytes≤cell ∨ cell+cellBytes≤frame+optionOffset := by
  omega

/-- The cached scalar SHAKE squeeze stays within the first rate block.
The LLVM shift mask selects the byte within the addressed 64-bit word. -/
theorem cached_squeeze_prefix (width position : Nat) (fit : width≤32) (live : position<width) :
    position≠136 ∧ position<200 ∧ position/8<4 ∧
      (position*8 &&& 56)=8*(position%8) := by
  refine ⟨by omega,by omega,by omega,?_⟩
  have bound : position<32 := by omega
  interval_cases position <;> decide

/-- The checked grouped FORS index identifies the same tree lane and
column in the allocated table of rows. -/
theorem grouped_fors_cell (trees first active lane stride column : Nat)
    (groupFits : first+active≤trees) (live : lane<active) (col : column<stride) :
    let index := (first+lane)*stride+column
    index<trees*stride ∧ index/stride=first+lane ∧ index%stride=column := by
  have positive : 0<stride := by omega
  have row := Nat.mul_le_mul_right stride (show first+lane+1≤trees by omega)
  rw [Nat.add_mul, Nat.one_mul] at row
  dsimp
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.mul_comm (first+lane) stride, Nat.mul_add_div positive, Nat.div_eq_of_lt col, Nat.add_zero]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt col]

/-- A scalar FORS row starts with the secret and has one cell at
column `height + 1` for each admitted node height. -/
theorem scalar_fors_cell_span (trees tree depth column cellBytes : Nat)
    (row : tree<trees) (inside : column≤depth) :
    let index := tree*(depth+1)+column
    index*cellBytes+cellBytes ≤ trees*(depth+1)*cellBytes ∧
      index/(depth+1)=tree ∧ index%(depth+1)=column := by
  have routed := grouped_fors_cell trees tree 1 0 (depth+1) column
    (by omega) (by decide) (by omega)
  simp only [Nat.add_zero] at routed
  dsimp
  refine ⟨?_,routed.2⟩
  have span := Nat.mul_le_mul_right cellBytes (Nat.succ_le_of_lt routed.1)
  simpa [Nat.add_mul] using span

/-- The flag and payload after each successful action of the unique setter.
A failed weak compare exchange with no competing writer leaves the cell empty. -/
inductive Uncontended (α : Type) where
  | empty
  | running
  | written (value : α)
  | complete (value : α)

namespace Uncontended

variable {α : Type}

def word : Uncontended α → Nat
  | .empty => 3
  | .running | .written _ => 1
  | .complete _ => 0

def published : Uncontended α → Option α
  | .complete v => some v
  | _ => none

inductive Action where
  | retry | claim | write | release
  deriving DecidableEq

inductive Step (v : α) : Uncontended α → Action → Uncontended α → Prop where
  | retry : Step v .empty .retry .empty
  | claim : Step v .empty .claim .running
  | write : Step v .running .write (.written v)
  | release : Step v (.written v) .release (.complete v)

/-- The callback heap changes at the release exchange. The two preceding
operations cannot expose either an uninitialized or an unpublished payload. -/
theorem Step.projects {v : α} {before after : Uncontended α} {action} (step : Step v before action after) :
    after.published = before.published ∨ (before.published = none ∧ after.published = some v) := by
  cases step <;> simp [published]

inductive Trace (v : α) : Uncontended α → List Action → Uncontended α → Prop where
  | done (s) : Trace v s [] s
  | next {s t u action rest} : Step v s action t → Trace v t rest u → Trace v s (action::rest) u

/-- The successful path of the unique setter after any finite number of
spurious failures of the weak compare exchange. -/
theorem retry_then_publish (v : α) (failures : Nat) :
    Trace v .empty (List.replicate failures .retry ++ [.claim,.write,.release]) (.complete v) := by
  induction failures with
  | zero => exact .next .claim (.next .write (.next .release (.done _)))
  | succ n ih => simpa only [List.replicate_succ,List.cons_append] using Trace.next Step.retry ih

/-- Lost reservations inside the native claim and exchange helpers are
internal steps. Their finite retry prefixes erase before the LLVM trace. -/
theorem exclusive_retries_publish (v : α) (claimRetries exchangeRetries : Nat) :
    Trace v .empty ((List.replicate claimRetries (none : Option Action) ++
      [some Action.claim, some Action.write] ++ List.replicate exchangeRetries none ++
      [some Action.release]).filterMap id) (.complete v) := by
  simpa using retry_then_publish v 0

theorem Trace.visible_after_release {v : α} {before after : Uncontended α} {actions}
    (ran : Trace v before actions after) :
    after.published = if Action.release ∈ actions then some v else before.published := by
  induction ran with
  | done => simp
  | next step _ ih => cases step <;> simp_all [published]

/-- Observable effects at normal return from the initializer. The input
option initially owns `v`. Only the backend route consumes that option. -/
inductive Initialize (v : α) : Uncontended α → List Action → Uncontended α → Option α → Prop where
  | already (old : α) : Initialize v (.complete old) [] (.complete old) (some v)
  | publish {actions : List Action} {out : α}
      (backend : Trace v .empty actions (.complete out)) :
      Initialize v .empty actions (.complete out) none

theorem Initialize.effects {v : α} {before after : Uncontended α} {actions remaining}
    (ran : Initialize v before actions after remaining) :
    (after.published, remaining) =
      match before.published with
      | none => (some v, none)
      | some old => (some old, some v) := by
  cases ran with
  | already => rfl
  | publish backend =>
    have h := backend.visible_after_release
    split at h <;> simp_all [published]

theorem Initialize.uncontended (v : α) (retries : Nat) :
    Initialize v .empty (List.replicate retries .retry ++ [.claim,.write,.release]) (.complete v) none :=
  .publish (retry_then_publish v retries)

/-- The owned byte image at the cached caller boundary starts with the option
tag and has exactly one digest after it. -/
def decodeDigest (width : Nat) (image : List U8) : Option (List U8) :=
  match image with
  | tag :: digest => if tag = 1#u8 ∧ digest.length = width then some digest else none
  | [] => none

theorem Initialize.tagged_digest (width retries : Nat) (image : List U8)
    (present : image.head? = some 1#u8) (size : image.length = width+1) :
    decodeDigest width image = some image.tail ∧
      Initialize image.tail .empty (List.replicate retries .retry ++ [.claim,.write,.release])
        (.complete image.tail) none := by
  refine ⟨?_, Initialize.uncontended _ _⟩
  cases image <;> simp_all [decodeDigest]

/-- A covered payload determines a digest in address order. Every byte of
the abstract publication comes from the corresponding option address. -/
theorem Initialize.from_written_bytes (width retries option : Nat) (memory : Nat → Option U8)
    (tag : memory option = some 1#u8)
    (written : ∀ i, i<width → (memory (option+1+i)).isSome) :
    ∃ digest : List U8, digest.length=width ∧
      (∀ i, i<width → digest[i]?=memory (option+1+i)) ∧
      decodeDigest width ((memory option).getD 0#u8 :: digest)=some digest ∧
      Initialize digest .empty (List.replicate retries .retry ++ [.claim,.write,.release])
        (.complete digest) none := by
  let digest := List.ofFn fun i : Fin width => (memory (option+1+i.val)).getD 0#u8
  have size : digest.length=width := by simp [digest]
  refine ⟨digest,size,?_,by simp [tag,decodeDigest,size],Initialize.uncontended _ _⟩
  intro i bound
  have inside : i<digest.length := by simpa [size] using bound
  have present := written i bound
  rw [List.getElem?_eq_getElem inside]
  cases read : memory (option+1+i) with
  | none => simp [read] at present
  | some byte => simp [digest,read]

theorem get_projects (state : Uncontended α) (l : Layout) (flag : Nat → Nat)
    (memory : Nat → α) (loaded : flag l.flag = state.word)
    (visible : ∀ v, state = .complete v → memory l.payload = v) :
    (getRef l flag).map memory = state.published := by
  cases state with
  | empty => simp [getRef, loaded, word, published]
  | running => simp [getRef, loaded, word, published]
  | written v => simp [getRef, loaded, word, published]
  | complete v => simp [getRef, loaded, word, published, visible v rfl]

end Uncontended

end ParallelOnceRead
