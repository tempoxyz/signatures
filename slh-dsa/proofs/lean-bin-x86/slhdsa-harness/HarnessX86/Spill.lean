import HarnessX86.Frame
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

/-- Spill slots listed in increasing address order, starting at the final
stack pointer. The pushes themselves run in the opposite order. -/
def spill (s : State) : Nat → List Nat → Memory
  | _, [] => s.mem
  | a, r::rs => (spill s (a+8) rs).writeLE a 8 (s.regs r).toNat

def slots (s : State) (m : Memory) (a : Nat) (rs : List Nat) : Prop :=
  ∀ i r, rs[i]? = some r → m.readLE (a + 8*i) 8 = (s.regs r).toNat

theorem spill_ok (s : State) (a : Nat) (rs : List Nat) : slots s (spill s a rs) a rs := by
  induction rs generalizing a with
  | nil => intro i r h; simp at h
  | cons r rs ih =>
    intro i z hz
    rw [spill]
    cases i with
    | zero =>
      simp at hz
      subst z
      exact readLE_self8 _ _ _
    | succ i =>
      rw [readLE_writeLE_disjoint _ _ (by omega),show a + 8*(i+1) = a+8+8*i by omega]
      exact ih _ _ _ (by simpa using hz)

theorem spill_frame (s : State) (a : Nat) (rs : List Nat) :
    MemFrame s.mem (spill s a rs) [(a,a+8*rs.length)] := by
  induction rs generalizing a with
  | nil => exact MemFrame.refl _ _
  | cons r rs ih =>
    rw [spill,List.length_cons]
    exact memFrame_write_in ((ih (a+8)).mono (by simp; intros; omega)) _ _ _ (by simp; intros; omega)

theorem slots.frame {s : State} {m t : Memory} {a : Nat} {rs : List Nat}
    (h : slots s m a rs) {z : List (Nat × Nat)} (hf : MemFrame m t z)
    (ho : Outside a (8*rs.length) z) : slots s t a rs := by
  intro i r hr
  have hi : i < rs.length := (List.getElem?_eq_some_iff.mp hr).choose
  rw [hf.readLE _ _ (ho.of_sub (by omega) (by omega)),h i r hr]

def zeroBlocks (m : Memory) : Nat → Nat → Memory
  | _, 0 => m
  | a, k + 1 => (zeroBlocks m (a+16) k).writeLE a 16 0

theorem zeroBlocks_ok (m : Memory) (a k : Nat) :
    zeroBlocks m a k = m.writeLE a (16*k) 0 := by
  induction k generalizing a with
  | zero =>
    refine mem_ext rfl (fun x => ?_)
    simp [writeLE,show ¬ (a ≤ x ∧ x < a) by omega,zeroBlocks]
  | succ k ih =>
    rw [zeroBlocks, ih, zeroPair, show 16 + 16*k = 16*(k+1) by omega]

theorem saved.r3 {s t : State} (h : saved s t) : t.regs 3 = s.regs 3 := h.1
theorem saved.r5 {s t : State} (h : saved s t) : t.regs 5 = s.regs 5 := h.2.1
theorem saved.r12 {s t : State} (h : saved s t) : t.regs 12 = s.regs 12 := h.2.2.1
theorem saved.r13 {s t : State} (h : saved s t) : t.regs 13 = s.regs 13 := h.2.2.2.1
theorem saved.r14 {s t : State} (h : saved s t) : t.regs 14 = s.regs 14 := h.2.2.2.2.1
theorem saved.r15 {s t : State} (h : saved s t) : t.regs 15 = s.regs 15 := h.2.2.2.2.2

end HarnessX86.Process
