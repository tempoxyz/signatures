import Release.ChainState

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
namespace SlhKeygenRelease.Advance
open Sponge Batch Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def Ready (t : State) := ∀ j, 16 ≤ j → j < 64 → atByte t j = 0#8

theorem ready (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) : Ready (state t) := by
  obtain ⟨t',ht',et⟩ := template_shape seed (List.replicate 16 0) hs (.inl (by simp))
  rw [List.length_replicate,ite_eq_left rfl,ht] at ht'
  obtain rfl := Result.ok_injective ht'
  obtain ⟨x,y,es⟩ := seedShape seed hs.le
  rw [List.length_replicate,es] at et
  change state t = _ at et
  intro j ha hb
  have e : (state t).get (j/8) = 0#64 := by
    rw [et]
    rcases show j/8 = 2 ∨ j/8 = 3 ∨ j/8 = 4 ∨ j/8 = 5 ∨ j/8 = 6 ∨ j/8 = 7 by omega with
      h|h|h|h|h|h <;> rw [h] <;> rfl
  simp [atByte,e,octet]

theorem read_input (t : State) (ht : Ready t) (a : Adrs) (msg : Bytes) (hm : msg.length = 16)
    (n : Nat) (hn : n < 256) (j : Nat) (hj : j < 200) :
    atByte (input t {a with word3 := n} msg) j =
      if h : 48 ≤ j ∧ j < 64 then (msg[j-48]'(by omega)).toBitVec
      else if j = 47 then BitVec.ofNat 8 n
      else if h : 16 ≤ j ∧ j < 47 then
        ((a.bytes.take 28 ++ [0,0,0])[j-16]'(by simp [Adrs.bytes,Spec.Fips205.toByte];omega)).toBitVec
      else atByte t j := by
  have hl : ({a with word3 := n} : Adrs).bytes.length = 32 := by simp [Adrs.bytes,Spec.Fips205.toByte]
  have hp : (a.bytes.take 28 ++ [0,0,0]).length = 31 := by simp [Adrs.bytes,Spec.Fips205.toByte]
  rw [input_view _ _ _ hm j hj]
  by_cases h : 16 ≤ j ∧ j < 64
  · rw [dite_eq_left h,ht j h.1 h.2,BitVec.zero_xor]
    by_cases e : 48 ≤ j
    · rw [List.getElem_append_right (by omega),dite_eq_left (by omega)]
      simp only [hl,show j-16-32 = j-48 by omega]
    · rw [List.getElem_append_left (by omega),dite_eq_right (by omega)]
      simp only [stamp a n hn]
      by_cases eq : j = 47
      · subst j; rw [ite_eq_left rfl,List.getElem_append_right (by omega)]
        simp only [hp]; rfl
      · rw [ite_eq_right eq,dite_eq_left (by omega),List.getElem_append_left (by omega)]
  · rw [dite_eq_right h,dite_eq_right (by omega),ite_eq_right (by omega),dite_eq_right (by omega)]

theorem replace (t : State) (ht : Ready t) (a : Adrs) (msg : Bytes) (hm : msg.length = 16)
    (n : Nat) (hn : n < 15) (y : State) :
    update (input t {a with word3 := n} msg) y =
      input t {a with word3 := n+1} (squeeze 136 y 0 16) := by
  apply atByte_ext
  intro j hj
  rw [update_view _ _ _ hj,read_input _ ht _ _ hm n (by omega) _ hj,
    read_input _ ht _ _ (squeeze_length ..) (n+1) (by omega) _ hj]
  by_cases e : 48 ≤ j ∧ j < 64
  · rw [ite_eq_left e,dite_eq_left e,squeeze_get _ _ _ _ (by decide) (by omega),Nat.zero_add]
  · rw [ite_eq_right e,dite_eq_right e,dite_eq_right e]
    split
    · rw [BitVec.ofNat_add]; rfl
    · rfl

theorem permute (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) (a : Adrs)
    (msg : Bytes) (hm : msg.length = 16) :
    keccakF1600 (input (state t) a msg) = finalize 136 31 (absorb 136 (seed ++ a.bytes ++ msg)) := by
  obtain ⟨t',ht',_,ep,_⟩ := template_refines_fips205 seed a msg hs (.inl hm)
  rw [ite_eq_left hm,ht] at ht'
  obtain rfl := Result.ok_injective ht'
  have e : lanes t = state t := rfl
  simp only [e,input_fold (state t) a msg hm] at ep
  exact ep

end SlhKeygenRelease.Advance
