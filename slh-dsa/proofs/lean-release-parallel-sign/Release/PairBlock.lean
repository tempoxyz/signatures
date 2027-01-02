import Release.Window

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.ManyUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct Lanes

theorem pair_columns (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 4#usize = ok t)
    (b : Rows) (h : Frame (state t) 8 b) (w : Payload) (wa wm wr : Slice U64)
    (hw : w.val.take 8 = wa.val ++ wm.val ++ wr.val) (ha : wa.val.length = 4) (hm : wm.val.length = 2) (hr : wr.val.length = 2) :
    let fin := (rateWords (rateWords (rateWords (state t,2) wa 4) wm 2) wr 2).1
    run_6_loop0_loop0_loop0 ⟨0#usize,8#usize⟩ b 0#usize w = ok (rateColumns fin) ∧
    Frame (state t) 8 (rateColumns fin) ∧ clearCapacity fin = fin := by
  obtain ⟨buf,hb,eb⟩ := copy_columns b w 8#usize (by decide) (by decide)
  obtain ⟨t',ht',et⟩ := template_shape seed (List.replicate 32 0) hs (.inr (by simp))
  rw [List.length_replicate, ite_eq_right (by decide), ht] at ht'
  obtain rfl := Result.ok_injective ht'
  obtain ⟨x,y,es⟩ := seedShape seed hs.le
  rw [List.length_replicate, es] at et
  change state t = _ at et
  let fin := (rateWords (rateWords (rateWords (state t,2) wa 4) wm 2) wr 2).1
  have keep : Frame (state t) 8 buf := by
    intro j hj hk
    rw [eb j hj, dite_eq_right (by simp; omega), h j hj hk]
  have zero (j : Nat) (hj : 2 ≤ j) (hl : j < 10) : (state t).get j = 0#64 := by
    rw [et]
    rcases show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  let sa := rateWords (state t,2) wa 4
  let sm := rateWords sa wm 2
  obtain ⟨pa,ga⟩ := window (state t,2) wa 4 (by simp)
  change sa.2 = 6 at pa
  obtain ⟨pm,gm⟩ := window sa wm 2 (by omega)
  rw [pa] at pm gm
  change sm.2 = 8 at pm
  obtain ⟨_,gr⟩ := window sm wr 2 (by omega)
  rw [pm] at gr
  have get (j : Nat) (hj : j < 25) :
      fin.get j = if 8 ≤ j ∧ j < 10 then (wr.val[j-8]?.getD 0#u64).bv
        else if 6 ≤ j ∧ j < 8 then (wm.val[j-6]?.getD 0#u64).bv
        else if 2 ≤ j ∧ j < 6 then (wa.val[j-2]?.getD 0#u64).bv else (state t).get j := by
    have em := gm j hj
    have er := gr j hj
    have ea := ga j hj
    change sa.1.get j = _ at ea
    change sm.1.get j = _ at em
    change fin.get j = _ at er
    rw [er, em, ea]
    dsimp only
    by_cases h : 2 ≤ j ∧ j < 10
    · rw [zero j h.1 h.2]
      split_ifs <;> simp only [BitVec.zero_xor] <;> omega
    · split_ifs <;> first | rfl | omega
  have same (j : Nat) (hj : j < 25) (hk : j < 2 ∨ 8+2 ≤ j) : fin.get j = (state t).get j := by
    rw [get j hj]; split_ifs <;> first | rfl | omega
  have eq : buf = rateColumns fin := by
    apply Std.Array.ext
    apply List.ext_getElem
    · simp
    intro j hj _
    have hl : j < 17 := by simpa using hj
    rw [rate_get _ _ hl]
    by_cases hk : j < 2 ∨ 8+2 ≤ j
    · rw [keep _ hl hk, same _ (by omega) hk]
    rw [eb _ hl, dite_eq_left (by simp; omega)]
    have he : (w.val[j-2]'(by simp; omega)) = ((wa.val ++ wm.val ++ wr.val)[j-2]'(by simp [ha,hm,hr]; omega)) := by
      have hp : j-2 < (w.val.take 8).length := by simp; omega
      simpa only [List.getElem_take] using
        (List.getElem_of_eq hw hp)
    rw [he]
    rw [get j (by omega)]
    by_cases right : 8 ≤ j
    · rw [List.getElem_append_right (by simp [ha,hm]; omega), ite_eq_left (by omega)]
      simp only [List.length_append,ha,hm, List.getElem?_eq_getElem (by omega : j-8 < wr.val.length)]
      rfl
    rw [List.getElem_append_left (by simp [ha,hm]; omega), ite_eq_right (by omega)]
    by_cases hj' : j < 6
    · rw [List.getElem_append_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [List.getElem_append_right (by omega), ite_eq_left (by omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [ha, show j - 2 - 4 = j - 6 by omega]
      rfl
  rw [eq] at hb keep
  refine ⟨hb,keep,?_⟩
  apply cap_eq _ (state t)
  · rw [et]; rfl
  · intro j hj hl; exact same j hl (by omega)

end SlhSignRelease.Batch
