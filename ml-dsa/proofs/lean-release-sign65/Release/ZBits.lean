import Release.Wire

namespace MlRelease65.DecodeStrict
open MlRelease65.Wire

def word9 (a : Array UInt8) (off : Nat) : Nat :=
  a[off]!.toNat + a[off + 1]!.toNat * (2 ^ 8) + a[off + 2]!.toNat * (2 ^ 16) + a[off + 3]!.toNat * (2 ^ 24) + a[off + 4]!.toNat * (2 ^ 32) + a[off + 5]!.toNat * (2 ^ 40) + a[off + 6]!.toNat * (2 ^ 48) + a[off + 7]!.toNat * (2 ^ 56) + a[off + 8]!.toNat * (2 ^ 64)

def zStep18 (g1 : Int) (a : Array UInt8) (off : Nat) (acc : Array Int) (g : Nat) :=
  let v := word9 a (off + 9 * g)
  acc.push (g1 - (v % 2^18 : Nat))
    |>.push (g1 - ((v / 2^18) % 2^18 : Nat))
    |>.push (g1 - ((v / 2^36) % 2^18 : Nat))
    |>.push (g1 - ((v / 2^54) % 2^18 : Nat))

def word5 (a : Array UInt8) (off : Nat) : Nat :=
  a[off]!.toNat + a[off + 1]!.toNat * (2 ^ 8) + a[off + 2]!.toNat * (2 ^ 16) + a[off + 3]!.toNat * (2 ^ 24) + a[off + 4]!.toNat * (2 ^ 32)

theorem word5_lt (a : Array UInt8) (off : Nat) : word5 a off < 2^40 := by
  unfold word5
  have h0 := UInt8.toNat_lt (a[off]!)
  have h1 := UInt8.toNat_lt (a[off + 1]!)
  have h2 := UInt8.toNat_lt (a[off + 2]!)
  have h3 := UInt8.toNat_lt (a[off + 3]!)
  have h4 := UInt8.toNat_lt (a[off + 4]!)
  omega

def zStep20 (g1 : Int) (a : Array UInt8) (off : Nat) (acc : Array Int) (g : Nat) :=
  let v := word5 a (off + 5 * g)
  acc.push (g1 - (v % 2^20 : Nat))
    |>.push (g1 - ((v / 2^20) % 2^20 : Nat))

end MlRelease65.DecodeStrict
