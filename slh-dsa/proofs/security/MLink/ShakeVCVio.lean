import MLink.ShakePrimitives
import MLink.KeccakEq
import HashSig.SLHDSA.Security.ByteConformance
import HashSig.SLHDSA.Concrete.Codec

/-! # Our SHAKE primitives are VCVio's

`primitives_eq`: the SHAKE256 primitive bundle of the byte-level games (`ShakeSecurity.primitives`,
built on `Spec.shake256`) is VCVio's `SLHDSA.Concrete.shakePrimitives`. With `KeccakEq.shake256_eq`
this needs only that both lay out the hash inputs the same way. -/

namespace ShakeSecurity
open SLHDSA SLHDSA.Concrete MLink VCVio.Algorithms

theorem prefix_shake (A : ByteArray) (n : Nat) :
    byteArrayPrefixOrZero (Keccak.shake256 A n) n = hash (spA A) n := by
  apply Vector.toList_inj.mp
  rw [toList_byteArrayPrefixOrZero_shake256]
  have h := KeccakEq.shake256_eq A n
  change sp _ = Spec.shake256 (spA A) n at h
  simp [hash, ← h]

theorem spA_bytes {n : Nat} (v : Bytes n) : spA (bytesToByteArray v) = nd v := rfl

theorem spA_concat {n : Nat} (ys : List (Bytes n)) : spA (concatBytes ys) = nds ys := by
  simp only [spA, toList_data_concatBytes, nds, sp, List.map_flatten, List.map_map, List.flatMap]
  rfl

theorem spA_address (a : Adrs) : spA (shakeAddress a) = nd a.toVector := rfl

variable (p : SLHDSA.Params)

theorem thash_eq : (fun pk key ys => hash (nd pk ++ nd key ++ nds ys) p.n) = shakeThash p := by
  funext pk key ys
  simp only [shakeThash, shakeAddressKey, prefix_shake, spA_append, spA_bytes, spA_concat]

theorem prf_eq : (fun (pk sk : Bytes p.n) a => hash (nd pk ++ nd a.toVector ++ nd sk) p.n) = shakePRF := by
  funext pk sk a
  simp only [shakePRF, prefix_shake, spA_append, spA_bytes, spA_address]

theorem prfmsg_eq : (fun (sk rand : Bytes p.n) msg => hash (nd sk ++ nd rand ++ sp msg) p.n) = shakePRFmsg := by
  funext sk rand msg
  simp only [shakePRFmsg, prefix_shake, spA_append, spA_bytes, spA_mk]

theorem hmsg_eq : (fun r pk root msg => hash (nd r ++ nd pk ++ nd root ++ sp msg) p.m) = shakeHmsg p := by
  funext r pk root msg
  simp only [shakeHmsg, prefix_shake, spA_append, spA_bytes, spA_mk]

/-- The SHAKE bundle of the byte-level games is VCVio's `shakePrimitives`. -/
theorem primitives_eq : primitives p = shakePrimitives p := by
  simp only [primitives, shakePrimitives]
  rw [thash_eq, prf_eq, prfmsg_eq, hmsg_eq]

/-! ### Transport along `primitives_eq`

Both bundles and both wire codecs are built from four hash functions over byte vectors, so a
statement about one transports to the other by rewriting those functions. -/

/-- The four hash functions of a SHAKE bundle over byte-vector carriers. -/
structure Fns where
  thash : Bytes p.n → Bytes 32 → List (Bytes p.n) → Bytes p.n
  prf : Bytes p.n → Bytes p.n → Adrs → Bytes p.n
  prfmsg : Bytes p.n → Bytes p.n → List Byte → Bytes p.n
  hmsg : Bytes p.n → Bytes p.n → Bytes p.n → List Byte → Bytes p.m

variable {p}

def Fns.prims (f : Fns p) : Primitives p where
  PkSeed := Bytes p.n
  SkSeed := Bytes p.n
  SkPrf := Bytes p.n
  Y := Bytes p.n
  AdrsKey := Bytes 32
  adrsToKey := Adrs.toVector
  yToBytes := id
  Thash := f.thash
  PRF := f.prf
  PRFmsg := f.prfmsg
  Hmsg := f.hmsg

def Fns.codec (f : Fns p) : CoreWireCodec p f.prims.core where
  pkSeed := WireCodec.bytes p.n
  skSeed := WireCodec.bytes p.n
  skPrf := WireCodec.bytes p.n
  y := WireCodec.bytes p.n
  y_toBytes := fun _ => rfl

variable (p)

def ours : Fns p := ⟨fun pk key ys => hash (nd pk ++ nd key ++ nds ys) p.n,
  fun pk sk a => hash (nd pk ++ nd a.toVector ++ nd sk) p.n,
  fun sk rand msg => hash (nd sk ++ nd rand ++ sp msg) p.n,
  fun r pk root msg => hash (nd r ++ nd pk ++ nd root ++ sp msg) p.m⟩

def theirs : Fns p := ⟨shakeThash p, shakePRF, shakePRFmsg, shakeHmsg p⟩

instance (f : Fns p) : DecidableEq f.prims.Y := inferInstanceAs (DecidableEq (Bytes p.n))

theorem ours_eq : ours p = theirs p := by
  simp only [ours, theirs, Fns.mk.injEq]
  exact ⟨thash_eq p, prf_eq p, prfmsg_eq p, hmsg_eq p⟩

end ShakeSecurity
