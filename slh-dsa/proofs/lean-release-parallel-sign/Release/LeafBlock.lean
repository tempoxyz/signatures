import Release.Fill
import Release.Write

open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.ManyUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct Lanes

def Frame (t : State) (n : Nat) (b : Rows) : Prop :=
  ∀ j (hj : j < 17), j < 2 ∨ n + 2 ≤ j →
    (b.val[j]'(by simp; omega)) = singleton ⟨t.get j⟩

theorem frame_init (t : State) (n : Nat) : Frame t n (rateColumns t) := by
  intro j hj _
  exact rate_get t j hj

theorem leaf_columns {N : Usize} (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t)
    (b : Rows) (h : Frame (state t) 6 b) (w : Array U64 N) (hn : 6 ≤ N.val) (wa wm : Slice U64)
    (hw : w.val.take 6 = wa.val ++ wm.val) (ha : wa.val.length = 4) (hm : wm.val.length = 2) :
    let fin := (rateWords (rateWords (state t,2) wa 4) wm 2).1
    putWords ⟨0#usize,6#usize⟩ b 0#usize w = ok (rateColumns fin) ∧
    Frame (state t) 6 (rateColumns fin) ∧ clearCapacity fin = fin := by
  obtain ⟨buf,hb,eb⟩ := copy_columns b w 6#usize (by decide) hn
  obtain ⟨t',ht',et⟩ := template_shape seed (List.replicate 16 0) hs (.inl (by simp))
  rw [List.length_replicate, ite_eq_left rfl, ht] at ht'
  obtain rfl := Result.ok_injective ht'
  obtain ⟨x,y,es⟩ := seedShape seed hs.le
  rw [List.length_replicate, es] at et
  change state t = _ at et
  let fin := (rateWords (rateWords (state t,2) wa 4) wm 2).1
  have keep : Frame (state t) 6 buf := by
    intro j hj hk
    rw [eb j hj, dite_eq_right (by simp; omega), h j hj hk]
  have same (j : Nat) (hj : j < 17) (hk : j < 2 ∨ 6+2 ≤ j) : fin.get j = (state t).get j := by
    unfold fin
    rcases show j = 0 ∨ j = 1 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨
      j = 14 ∨ j = 15 ∨ j = 16 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have eq : buf = rateColumns fin := by
    apply Std.Array.ext
    apply List.ext_getElem
    · simp
    intro j hj _
    have hl : j < 17 := by simpa using hj
    rw [rate_get _ _ hl]
    by_cases hk : j < 2 ∨ 6+2 ≤ j
    · rw [keep _ hl hk, same _ hl hk]
    rw [eb _ hl, dite_eq_left (by simp; omega)]
    have he : (w.val[j-2]'(by simp; omega)) = ((wa.val ++ wm.val)[j-2]'(by simp [ha,hm]; omega)) := by
      have hp : j-2 < (w.val.take 6).length := by simp; omega
      simpa only [List.getElem_take] using
        (List.getElem_of_eq hw hp)
    rw [he]
    unfold fin
    rw [et]
    by_cases hj' : j < 6
    · rw [List.getElem_append_left (by omega)]
      rcases show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega with rfl|rfl|rfl|rfl <;>
        simp [rateWords, State.get, State.set, xorByte, ha]
    · rw [List.getElem_append_right (by omega)]
      simp only [ha]
      rcases show j = 6 ∨ j = 7 by omega with rfl|rfl <;>
        simp [rateWords, State.get, State.set, xorByte, hm]
  rw [eq] at hb keep
  refine ⟨hb,keep,?_⟩
  rw [et]; rfl

end SlhSignRelease.Batch
