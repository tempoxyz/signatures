import Aeneas
import Spec.Fips205

open Spec.Fips205
namespace SlhKeygenRelease.Fixture

def part (n : Nat) : Bytes := (List.range 16).map fun i => UInt8.ofNat (n+i)

def root : Bytes := [0x89,0xfd,0x81,0xfd,0xbb,0x5b,0x94,0x12,0x9b,0x14,0x76,0x1b,0xdc,0x6b,0xf6,0x82]

/- Executable check of both key encodings for seed bytes 00 through 2f.
   This check is independent of the refinement proof. -/
#guard keyGenInternal shake_128s (part 0) (part 16) (part 32) ==
  (part 0 ++ part 16 ++ part 32 ++ root, part 32 ++ root)

end SlhKeygenRelease.Fixture
