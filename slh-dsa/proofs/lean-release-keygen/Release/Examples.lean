import Release.Witness
import Release.Fixture

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhKeygenRelease.Fixture
open Direct

def sk : Node := Array.make 16#usize [
  0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8,
  8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8]

def prf : Node := Array.make 16#usize [
  16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8, 23#u8,
  24#u8, 25#u8, 26#u8, 27#u8, 28#u8, 29#u8, 30#u8, 31#u8]

def pk : Node := Array.make 16#usize [
  32#u8, 33#u8, 34#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8,
  40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 45#u8, 46#u8, 47#u8]

theorem inputs : bytes sk = part 0 ∧ bytes prf = part 16 ∧ bytes pk = part 32 :=
  ⟨rfl,rfl,rfl⟩

theorem fixture : ∃ k, keygen sk prf pk = ok k ∧
    keyBytes k = keyGenInternal shake_128s (part 0) (part 16) (part 32) := by
  have h := keygen_witness sk prf pk
  rw [inputs.1,inputs.2.1,inputs.2.2] at h
  exact h

end SlhKeygenRelease.Fixture
