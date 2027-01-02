import Release.Assembly

open Spec.Fips205
namespace SlhParallel.Plan

def treeJob (sk pk : Bytes) (a : Adrs) (index leaf : Nat) : Bytes :=
  forsSkGen shake_128s sk pk a (index * 4096 + leaf) ++
    forsAuth shake_128s sk index leaf pk a

def forest (md sk pk : Bytes) (a : Adrs) :=
  let digits := base2b md 12 14
  ((List.range 14).map fun i => treeJob sk pk a i digits[i]!).flatten

theorem forest_eq (md sk pk : Bytes) (a : Adrs) :
    forest md sk pk a = forsSign shake_128s md sk pk a := by
  rw [forsSign, List.flatMap_def]
  rfl

/-- Byte-level specification of the job plan. WOTS tables and XMSS
    subtrees are prepared without access to the FORS public key. -/
def internal (key msg rnd : Bytes) : Bytes :=
  let sk := skParts shake_128s key
  let r := PRFmsg shake_128s sk.skPrf rnd msg
  let d := Hmsg shake_128s r sk.pkSeed sk.pkRoot msg
  let md := d.take 21
  let tree := digestTree shake_128s d
  let leaf := digestLeaf shake_128s d
  let a : Adrs := ⟨0, tree, FORS_TREE, leaf, 0, 0⟩
  let fs := forest md sk.skSeed sk.pkSeed a
  let pk := forsPkFromSig shake_128s fs md sk.pkSeed a
  r ++ fs ++ signHt sk.skSeed sk.pkSeed tree leaf pk

def framed (key msg ctx rnd : Bytes) : Option Bytes :=
  if ctx.length > 255 then none else
    some (internal key ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg) rnd)

theorem internal_eq (key msg rnd : Bytes) :
    internal key msg rnd = signInternal shake_128s key msg rnd := by
  dsimp only [internal]
  rw [signHt_eq, forest_eq]
  rfl

theorem framed_eq (key msg ctx rnd : Bytes) :
    framed key msg ctx rnd = sign shake_128s key msg ctx rnd := by
  unfold framed sign
  rw [internal_eq]

end SlhParallel.Plan
