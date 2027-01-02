import Release.Layers
import Release.Path.Rows
import Release.Path.Dispatch

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
namespace SlhSignRelease.Path
open Direct
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

/-- Layer, tree and signing keypair. Each batch overwrites the keypair field. -/
structure Site where
  layer : U32
  tree : U64
  leaf : U32

def Site.base (p : Site) := Ht.locKey p.layer p.tree p.leaf
def Site.top (p : Site) := Ht.location p.layer p.tree

/-- Both extracted batch layouts use 35 consecutive chain slots per row.
    The row-to-leaf function is either an offset or a lookup in the seven
    indices supplied by the authentication path. -/
def chainAt (top : Adrs) (sk pk : Bytes) (first : Nat → Nat) (k : Nat) : Bytes :=
  let leaf := first (k / 35)
  let col := k % 35
  let addr := wotsLeafAdrs top leaf
  let x := PRF shake_128s pk sk { wotsPrfAdrs addr with word2 := col }
  chain shake_128s x 0 15 pk { addr with word2 := col }

def leafAt (top : Adrs) (sk pk : Bytes) (first : Nat → Nat) (offset : Nat) : Bytes :=
  let msg := (List.range 35).flatMap fun j => chainAt top sk pk first (35 * offset + j)
  T shake_128s pk (wotsPkAdrs (wotsLeafAdrs top (first offset))) msg

theorem leaf_eq (top : Adrs) (sk pk : Bytes) (first : Nat → Nat) (offset : Nat) :
    leafAt top sk pk first offset = xmssNode shake_128s sk (first offset) 0 pk top := by
  rw [xmssNode, wotsPkGen, leafAt]
  change T _ _ _ ((List.range 35).flatMap _) = T _ _ _ ((List.range 35).flatMap _)
  apply congrArg (T shake_128s pk (wotsPkAdrs (wotsLeafAdrs top (first offset))))
  apply List.flatMap_congr
  intro j hj
  have h := List.mem_range.mp hj
  simp only [chainAt, show (35 * offset + j) / 35 = offset by omega,
    show (35 * offset + j) % 35 = j by omega, wotsSk]
  rfl

abbrev PrfAddr := slh_dsa.address.WotsPrf
variable (p : Site)

abbrev ChainsRow := Array Node 35#usize
abbrev Matrix := Array ChainsRow 8#usize
def blankMatrix : Matrix := Array.repeat 8#usize (Array.repeat 35#usize (Array.repeat 16#usize 0#u8))
def digits (n : U32) := Array.repeat 8#usize (Array.repeat 35#usize n)

def prfAddr : PrfAddr :=
  ⟨⟨p.layer⟩,⟨0#u32⟩,⟨p.tree⟩,⟨5#u32⟩,⟨p.leaf⟩,⟨0#u32⟩,⟨0#u32⟩⟩

def pkAddr : slh_dsa.address.WotsPk :=
  ⟨⟨p.layer⟩,⟨0#u32⟩,⟨p.tree⟩,⟨1#u32⟩,⟨p.leaf⟩,⟨0#u64⟩⟩

theorem prf_addr : slh_dsa.address.WotsHash.prf_adrs p.base = ok (prfAddr p) := by
  unfold slh_dsa.address.WotsHash.prf_adrs slh_dsa.address.WotsPrf.Insts.Slh_dsaAddressAddress.TYPE_CONST
  rw [U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok]
  rfl

theorem pk_addr : slh_dsa.address.WotsHash.pk_adrs p.base = ok (pkAddr p) := by
  unfold slh_dsa.address.WotsHash.pk_adrs slh_dsa.address.WotsPk.Insts.Slh_dsaAddressAddress.TYPE_CONST
  rw [U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U64.Insts.CoreConvertIntoU64BigEndian.into,bind_ok]
  rfl

theorem all_digits (v : U32) :
    (flatten (digits v)).val = List.replicate 280 v := by
  have aux (n : Nat) :
      (List.replicate n (Array.repeat 35#usize v)).flatMap Array.val = List.replicate (n*35) v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,Array.repeat_val,← List.replicate_add]
      simp [Nat.add_mul,Nat.add_comm]
  rw [flatten,Slice.from_val,digits,Array.repeat_val]
  exact aux 8

end SlhSignRelease.Path
