import Spec.Sha256

/-!
# Facts about the FIPS 180-4 transcription

The message schedule as a recurrence on \`schedule block\`, used to connect the
binary's expansion loop to \`Spec.SHA256.schedule\`.
-/

namespace RpqBinary
open Spec Spec.SHA256

theorem scheduleStep_lt (w : List Word) (j : Nat) (hj : j < w.length) :
    (scheduleStep w)[j]! = w[j]! := by
  unfold scheduleStep
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_left hj]

theorem scheduleStep_last (w : List Word) :
    (scheduleStep w)[w.length]! =
      ssig1 w[w.length - 2]! + w[w.length - 7]! + ssig0 w[w.length - 15]! + w[w.length - 16]! := by
  unfold scheduleStep
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem repeat_len (bw : List Word) (k : Nat) :
    (Nat.repeat scheduleStep k bw).length = bw.length + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (scheduleStep (Nat.repeat scheduleStep k bw)).length = _
    simp [scheduleStep, ih]; omega

theorem repeat_le (bw : List Word) (k k' j : Nat) (hk : k ≤ k') (hj : j < bw.length + k) :
    (Nat.repeat scheduleStep k' bw)[j]! = (Nat.repeat scheduleStep k bw)[j]! := by
  induction k' with
  | zero => have : k = 0 := by omega
            subst this; rfl
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k' + 1) with h | h
    · show (scheduleStep (Nat.repeat scheduleStep k' bw))[j]! = _
      rw [scheduleStep_lt _ _ (by rw [repeat_len]; omega), ih (by omega)]
    · have : k = k' + 1 := by omega
      subst this; rfl

theorem blockWords_length (b : Bytes) : (blockWords b).length = 16 := by
  simp [blockWords]

theorem schedule_lt16 (b : Bytes) (j : Nat) (hj : j < 16) :
    (schedule b)[j]! = (blockWords b)[j]! := by
  unfold schedule
  rw [repeat_le _ 0 48 j (by omega) (by rw [blockWords_length]; omega)]
  rfl

theorem schedule_ge16 (b : Bytes) (t : Nat) (h1 : 16 ≤ t) (h2 : t < 64) :
    (schedule b)[t]! = ssig1 (schedule b)[t - 2]! + (schedule b)[t - 7]! +
      ssig0 (schedule b)[t - 15]! + (schedule b)[t - 16]! := by
  have hbl := blockWords_length b
  unfold schedule
  obtain ⟨k, rfl⟩ : ∃ k, t = 16 + k := ⟨t - 16, by omega⟩
  rw [repeat_le _ (k + 1) 48 _ (by omega) (by omega)]
  have hl := repeat_len (blockWords b) k
  rw [hbl] at hl
  show (scheduleStep (Nat.repeat scheduleStep k (blockWords b)))[16 + k]! = _
  have := scheduleStep_last (Nat.repeat scheduleStep k (blockWords b))
  rw [hl] at this
  rw [this]
  rw [repeat_le _ k 48 _ (by omega) (by omega), repeat_le _ k 48 _ (by omega) (by omega),
    repeat_le _ k 48 _ (by omega) (by omega), repeat_le _ k 48 _ (by omega) (by omega)]

end RpqBinary
