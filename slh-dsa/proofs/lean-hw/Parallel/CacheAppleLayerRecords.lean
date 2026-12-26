import Parallel.CacheAppleTreeOutput

namespace CacheopsRust.cache.parallelSign.AppleAllocator

def machineLocation (hp : Nat) (tree : BitVec 64) (leaf : BitVec 32) : Nat → BitVec 64 × BitVec 32
  | 0 => (tree,leaf)
  | layer+1 =>
    let t := (machineLocation hp tree leaf layer).1
    let shift := hp &&& 63
    (t >>> shift, (t &&& ~~~ ((-1 : BitVec 64) <<< shift)).setWidth 32)

theorem machineLocation_spec (hp : Nat) (levels : hp≤9) (tree : BitVec 64) (leaf : BitVec 32) (j : Nat) :
    let loc := machineLocation hp tree leaf j
    (loc.1.toNat,loc.2.toNat)=ParallelSigning.loc hp tree.toNat leaf.toNat j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have prev := congrArg Prod.fst ih
    change (machineLocation hp tree leaf j).1.toNat=(ParallelSigning.loc hp tree.toNat leaf.toNat j).1 at prev
    simpa only [machineLocation,ParallelSigning.loc,←prev] using
      layer_producer_step (machineLocation hp tree leaf j).1 hp levels

/-- Five native stores initialize the 28 address-field bytes and the
    four-byte leaf. Padding at offsets 28–31 and 36–39 retains its old value. -/
def layerByte (tree leaf layer off : Nat) : Option UInt8 :=
  let byte := fun (v k : Nat) => UInt8.ofNat (v/256^k)
  if off<8 then some (byte tree off)
  else if off<12 then some (byte layer (off-8))
  else if off<28 then some 0
  else if 32≤off ∧ off<36 then some (byte leaf (off-32))
  else none

def buildLayerImage (base hp : Nat) (tree : BitVec 64) (leaf : BitVec 32)
    (old : Nat → UInt8) : Nat → Nat → UInt8
  | 0 => old
  | j+1 => fun a =>
    let before := buildLayerImage base hp tree leaf old j a
    let loc := machineLocation hp tree leaf j
    if base+j*40≤a ∧ a<base+(j+1)*40 then
      (layerByte loc.1.toNat loc.2.toNat j (a-(base+j*40))).getD before
    else before

theorem buildLayerImage_byte (base hp : Nat) (tree : BitVec 64) (leaf : BitVec 32)
    (old : Nat → UInt8) (count j off : Nat) (inside : j<count) (within : off<40) :
    let loc := machineLocation hp tree leaf j
    buildLayerImage base hp tree leaf old count (base+j*40+off) =
      (layerByte loc.1.toNat loc.2.toNat j off).getD (old (base+j*40+off)) := by
  have past (k a : Nat) (outside : base+k*40≤a) : buildLayerImage base hp tree leaf old k a=old a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [buildLayerImage]
      rw [ite_eq_right (by omega),ih (by omega)]
  dsimp only
  induction count with
  | zero => omega
  | succ k ih =>
    by_cases same : j=k
    · subst j
      simp only [buildLayerImage]
      rw [ite_eq_left (by omega),past k _ (by omega)]
      simp
    · simp only [buildLayerImage]
      rw [ite_eq_right (by omega),ih (by omega)]

/-- Reading the constructed record yields the FIPS tree, layer and leaf
    for this visit. The two 64-bit zero stores clear all four address words. -/
theorem layer_fields (base hp : Nat) (levels : hp≤9) (tree : BitVec 64) (leaf : BitVec 32)
    (old : Nat → UInt8) (count j : Nat) (depth : count≤22) (inside : j<count) :
    let loc := ParallelSigning.loc hp tree.toNat leaf.toNat j
    let mem := buildLayerImage base hp tree leaf old count
    let row := base+j*40
    readBytes mem row 8=loc.1 ∧ readBytes mem (row+8) 4=j ∧
      (∀ k<16, mem (row+12+k)=0) ∧ readBytes mem (row+32) 4=loc.2 := by
  dsimp only
  let loc := machineLocation hp tree leaf j
  have treeVal := congrArg Prod.fst (machineLocation_spec hp levels tree leaf j)
  have leafVal := congrArg Prod.snd (machineLocation_spec hp levels tree leaf j)
  change loc.1.toNat=_ at treeVal
  change loc.2.toNat=_ at leafVal
  rw [←treeVal,←leafVal]
  have row := buildLayerImage_byte base hp tree leaf old count j
  refine ⟨readBytes_le _ _ _ _ loc.1.isLt ?_,readBytes_le _ _ _ _ (by omega) ?_,?_,
    readBytes_le _ _ _ _ loc.2.isLt ?_⟩
  · intro k hk
    rw [row k inside (by omega)]
    simp [layerByte,hk,loc]
  · intro k hk
    rw [Nat.add_assoc,row (8+k) inside (by omega)]
    simp [layerByte,show 8+k<12 by omega]
  · intro k hk
    rw [Nat.add_assoc,row (12+k) inside (by omega)]
    simp [layerByte,show ¬12+k<8 by omega,show 12+k<28 by omega]
  · intro k hk
    rw [Nat.add_assoc,row (32+k) inside (by omega)]
    simp [layerByte,show ¬32+k<8 by omega,show ¬32+k<12 by omega,show ¬32+k<28 by omega,show 32+k<36 by omega,loc]

/-- Start the row producer with the low bits of the two big-endian digest fields. -/
theorem digest_layer_fields (p : Spec.Params) (digest : Spec.Bytes) (base j : Nat)
    (old : Nat → UInt8) (shape : p.hp=p.h/p.d) (height : p.hp≤9)
    (treeWidth : p.h-p.hp≤64) (depth : p.d≤22) (inside : j<p.d) :
    let tree := BitVec.ofNat 64 (Spec.toInt ((digest.drop p.mdBytes).take p.treeBytes) % 2^(p.h-p.hp))
    let leaf := BitVec.ofNat 32 (Spec.toInt ((digest.drop (p.mdBytes+p.treeBytes)).take p.leafBytes) % 2^p.hp)
    let mem := buildLayerImage base p.hp tree leaf old p.d
    let loc := ParallelSigning.loc p.hp (Spec.digestTree p digest) (Spec.digestLeaf p digest) j
    let row := base+j*40
    readBytes mem row 8=loc.1 ∧ readBytes mem (row+8) 4=j ∧
      (∀ k<16, mem (row+12+k)=0) ∧ readBytes mem (row+32) 4=loc.2 := by
  have treeFits : Spec.digestTree p digest < 2^64 :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (show p.h-p.h/p.d≤64 by omega))
  have leafFits : Spec.digestLeaf p digest < 2^32 :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (show p.h/p.d≤32 by omega))
  have fields := layer_fields base p.hp height (BitVec.ofNat 64 (Spec.digestTree p digest))
    (BitVec.ofNat 32 (Spec.digestLeaf p digest)) old p.d j depth inside
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt treeFits,Nat.mod_eq_of_lt leafFits] at fields
  simpa only [shape,Spec.digestTree,Spec.digestLeaf] using fields

end CacheopsRust.cache.parallelSign.AppleAllocator
