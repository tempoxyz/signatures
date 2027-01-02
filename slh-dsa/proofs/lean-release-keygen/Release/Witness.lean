import Release.Keygen

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhKeygenRelease
open Direct

/-- Successful return of a concrete key, not just an equation on the
    result after encoding. -/
theorem keygen_witness (sk prf pk : Node) :
    ∃ k, keygen sk prf pk = ok k ∧
      keyBytes k = keyGenInternal shake_128s (bytes sk) (bytes prf) (bytes pk) := by
  obtain ⟨s,hs,hp⟩ := new_from_pk_seed_refines pk
  obtain ⟨root,hr,_⟩ := Xmss.bottom_up_of_leaves s sk _ hp
    (Wots.wots_of_compression s _ hp (t_many_refines s _ hp) sk)
  have hk := keygen_of_root sk prf pk root s hs hr
  have he := keygen_refines_fips205 sk prf pk
  rw [hk,bind_ok] at he
  exact ⟨_,hk,Result.ok_injective he⟩

abbrev Seed := Array U8 48#usize

def seedPart (a : Seed) (offset : Nat) (ho : offset ≤ 32) : Node :=
  Array.from ((a.val.drop offset).take 16)
    (by rw [List.length_take,List.length_drop,a.property];change min 16 (48-offset) = 16;omega)

/-- A flat seed splits into the three 16-byte arguments of the Gate B root. -/
theorem seed_parts (a : Seed) :
    bytes (seedPart a 0 (by decide)) ++ bytes (seedPart a 16 (by decide)) ++
      bytes (seedPart a 32 (by decide)) = a.val.map Wire.byte := by
  simp only [bytes,seedPart,Array.from_val,List.drop_zero,← List.map_append]
  rw [← List.take_add, ← List.take_add]
  rw [List.take_of_length_le (by simp)]

theorem keygen_48_refines_fips205 (a : Seed) :
    let sk := seedPart a 0 (by decide)
    let prf := seedPart a 16 (by decide)
    let pk := seedPart a 32 (by decide)
    ∃ k, keygen sk prf pk = ok k ∧ keyBytes k =
      keyGenInternal shake_128s (bytes sk) (bytes prf) (bytes pk) :=
  keygen_witness _ _ _

end SlhKeygenRelease
