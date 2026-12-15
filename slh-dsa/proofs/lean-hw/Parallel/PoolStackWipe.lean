module

public import Mathlib.Data.Int.Basic

@[expose] public section

namespace ParallelPool.StackWipe

/-- The offsets written by one zero-store loop. `lanes` is the number of
consecutive stores in one iteration, each `width` bytes wide. -/
def Writes (iterations lanes width offset : Nat) : Prop :=
  ∃ turn < iterations, ∃ lane < lanes, ∃ byte < width,
    offset = (turn * lanes + lane) * width + byte

theorem writes_iff (iterations lanes width offset : Nat) (lanePos : 0 < lanes)
    (widthPos : 0 < width) : Writes iterations lanes width offset ↔ offset < iterations * lanes * width := by
  constructor
  · rintro ⟨turn,ht,lane,hl,byte,hb,rfl⟩
    have wordBound : turn * lanes + lane < iterations * lanes := by
      calc
        turn * lanes + lane < (turn + 1) * lanes := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left hl _
        _ ≤ iterations * lanes := Nat.mul_le_mul_right _ (by omega)
    calc
      (turn * lanes + lane) * width + byte < (turn * lanes + lane + 1) * width := by
        rw [show (turn * lanes + lane + 1) * width = (turn * lanes + lane) * width + width by
          rw [Nat.add_mul, Nat.one_mul]]
        exact Nat.add_lt_add_left hb _
      _ ≤ iterations * lanes * width := Nat.mul_le_mul_right _ (by omega)
  · intro inside
    have wordBound : offset / width < iterations * lanes := (Nat.div_lt_iff_lt_mul widthPos).mpr inside
    have turnBound : offset / width / lanes < iterations := (Nat.div_lt_iff_lt_mul lanePos).mpr wordBound
    refine ⟨offset / width / lanes,turnBound,offset / width % lanes,Nat.mod_lt _ lanePos,
      offset % width,Nat.mod_lt _ widthPos,?_⟩
    rw [show offset / width / lanes * lanes + offset / width % lanes = offset / width by
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (offset / width) lanes]
    simpa [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div offset width).symm

/-- `entry` is the scrub function's entry stack pointer. The ABI-specific
prologue leaves `gap` bytes above its scratch stores. A normal execution
writes exactly this half-open interval in the decoded wipe loop. -/
def Zeroed (entry address : Int) (gap iterations lanes width : Nat) : Prop :=
  ∃ offset, Writes iterations lanes width offset ∧
    address = entry - gap - (iterations * lanes * width : Nat) + offset

theorem zeroed_iff (entry address : Int) (gap iterations lanes width : Nat)
    (lanePos : 0 < lanes) (widthPos : 0 < width) :
    Zeroed entry address gap iterations lanes width ↔
      entry - gap - (iterations * lanes * width : Nat) ≤ address ∧ address < entry - gap := by
  rw [Zeroed]
  constructor
  · rintro ⟨offset, written, rfl⟩
    have bound : offset < iterations * lanes * width := (writes_iff _ _ _ _ lanePos widthPos).mp written
    omega
  · rintro ⟨low,high⟩
    let delta := address - (entry - gap - (iterations * lanes * width : Nat))
    have nonneg : 0 ≤ delta := by omega
    have cast : (delta.toNat : Int) = delta := Int.toNat_of_nonneg nonneg
    refine ⟨delta.toNat, (writes_iff _ _ _ _ lanePos widthPos).mpr ?_, ?_⟩ <;> omega

end ParallelPool.StackWipe
