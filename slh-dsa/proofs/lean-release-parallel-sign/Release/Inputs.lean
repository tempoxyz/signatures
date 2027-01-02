import Release.Suite
import Release.Message
import Release.Split

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205

open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhSignRelease
open Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def forsBytes (sig : slh_dsa.fors.ForsSignature) : Bytes :=
  sig.val.flatMap fun t => Split.bytes t.sk ++ t.auth.val.flatMap Split.bytes

def htBytes (sig : slh_dsa.hypertree.HypertreeSig) : Bytes :=
  sig.val.flatMap fun t => t.sig.val.flatMap Split.bytes ++ t.auth.val.flatMap Split.bytes

def keyBytes (vk : slh_dsa.verifying_key.VerifyingKey) : Bytes :=
  Split.bytes vk.pk_seed ++ Split.bytes vk.pk_root

def signatureBytes (sig : slh_dsa.signature_encoding.Signature) : Bytes :=
  Split.bytes sig.randomizer ++ forsBytes sig.fors_sig ++ htBytes sig.ht_sig

theorem flat_length {α : Type} (xs : List α) (f : α → Bytes) (n : Nat)
    (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

theorem node_length (x : Node) : (Split.bytes x).length = 16 := by simp [Split.bytes]

theorem decode_key (vk : slh_dsa.verifying_key.VerifyingKey) :
    decodePk shake_128s (keyBytes vk) =
      some ⟨Split.bytes vk.pk_seed, Split.bytes vk.pk_root⟩ := by
  have len := node_length vk.pk_seed
  unfold decodePk keyBytes
  rw [ite_eq_right (by rw [List.length_append, len, node_length]; decide)]
  simp only [show shake_128s.n = 16 by rfl, ← len, List.take_left, List.drop_left]

theorem decode_signature (sig : slh_dsa.signature_encoding.Signature) :
    decodeSig shake_128s (signatureBytes sig) =
      some ⟨Split.bytes sig.randomizer, forsBytes sig.fors_sig, htBytes sig.ht_sig⟩ := by
  have hf : (forsBytes sig.fors_sig).length = 2912 := by
    unfold forsBytes
    rw [flat_length _ _ 208, Array.property]
    · rfl
    · intro x
      rw [List.length_append, node_length, flat_length _ _ 16 node_length, Array.property]; rfl
  have hh : (htBytes sig.ht_sig).length = 4928 := by
    unfold htBytes
    rw [flat_length _ _ 704, Array.property]
    · rfl
    · intro x
      rw [List.length_append, flat_length _ _ 16 node_length, flat_length _ _ 16 node_length,
        Array.property, Array.property]; rfl
  have hr := node_length sig.randomizer
  unfold decodeSig signatureBytes
  rw [ite_eq_right (by rw [List.length_append, List.length_append, hr, hf, hh]; decide)]
  simp only [show shake_128s.n = 16 by rfl, show shake_128s.forsSigBytes = 2912 by rfl,
    ← hr, ← hf, List.append_assoc, List.take_left, List.drop_left, ← List.drop_drop]

def forsStart (tree : U64) (leaf : U32) : slh_dsa.address.ForsTree :=
  ⟨⟨0#u32⟩,⟨0#u32⟩,⟨tree⟩,⟨3#u32⟩,⟨leaf⟩,⟨0#u32⟩,⟨0#u32⟩⟩

theorem fors_start (tree : U64) (leaf : U32) :
    slh_dsa.address.ForsTree.new tree leaf = ok (forsStart tree leaf) := by
  simp only [slh_dsa.address.ForsTree.new, U32.Insts.CoreConvertIntoU32BigEndian.into,
    U64.Insts.CoreConvertIntoU64BigEndian.into, bind_ok,
    slh_dsa.address.ForsTree.Insts.Slh_dsaAddressAddress.TYPE_CONST, forsStart]

end SlhSignRelease
