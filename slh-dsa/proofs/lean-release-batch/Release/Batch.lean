import Release.BatchGroups
import Release.Verify

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Fips205
namespace SlhRelease

def Batch.fips (x : Batch.Item) : Bool :=
  Spec.Fips205.verify shake_128s (keyBytes x.1) (bytes x.2.1) (bytes x.2.2.1)
    (signatureBytes x.2.2.2)

/-- The entire output buffer is specified, independently of its initial
contents. No restriction on the number of groups or on context lengths. -/
theorem batch_refines_fips205 (xs : Slice Batch.Item) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) :
    batch_with_context xs init =
      ok (Slice.from (xs.val.map Batch.fips) (by simp)) := by
  obtain ⟨out,hout,eq⟩ := Batch.portable_batch Batch.fips
    (fun x => verify_refines_fips205 _ _ _ _) xs init hlen
  rw [hout]
  exact congrArg Result.ok (Slice.ext _ _ (by rw [Slice.from_val];exact eq))

/-- Every in-bounds position, including positions after a group boundary,
returns its own key/message/context/signature decision. -/
theorem batch_item_refines_fips205 (xs : Slice Batch.Item) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) (i : Nat) (hi : i < xs.val.length) :
    (do let ys ← batch_with_context xs init; ok ys.val[i]?) = ok (some (Batch.fips xs.val[i])) := by
  rw [batch_refines_fips205 xs init hlen,bind_ok,Slice.from_val,List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem Batch.single_refines_fips205 (x : Batch.Item) :
    Batch.single x = ok (Batch.fips x) := by
  unfold Batch.single Batch.fips
  rw [verify_refines_fips205,bind_ok]
  split <;> simp_all only [core.result.Result.is_ok, Bool.not_eq_true]

/-- Compare returned bits with the ordered traversal of the extracted
single root. No failure is converted to a negative decision. -/
theorem batch_eq_single (xs : Slice Batch.Item) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) :
    (do let ys ← batch_with_context xs init; ok ys.val) = xs.val.mapM Batch.single := by
  rw [batch_refines_fips205 xs init hlen,bind_ok,Slice.from_val]
  have same : Batch.single = fun x => (pure (Batch.fips x) : Result Bool) :=
    funext Batch.single_refines_fips205
  rw [same,List.mapM_pure]
  rfl

/-- If the output length is wrong the API's assertion runs before dispatch. -/
theorem batch_length_mismatch (xs : Slice Batch.Item) (init : Slice Bool)
    (hlen : init.val.length ≠ xs.val.length) :
    batch_with_context xs init = fail .panic := by
  have ne : xs.len ≠ init.len := fun h => hlen (congrArg UScalar.val h.symm)
  unfold batch_with_context
    slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.verify_batch_each_with_context
  simp only [ne,↓reduceIte,core.fmt.Arguments.from_str,Mono.assert_failed,bind_fail]
  erw [bind_ok,bind_fail]

/-- Portable Keccak backend dispatch and permutation refinement for SLH-DSA
SHAKE-128s release MIR: initialization selects the portable backend, single-lane
`keccak_p` refines `Spec.Keccak.keccakF1600`, and lane-batched `first_block_6`
refines FIPS 205 `F` and `H`. -/
theorem backend_refines :
    keccak.Keccak.new = ok ⟨⟨(), ()⟩⟩ ∧
    (∀ (a : Array U64 25#usize),
      keccak.backends.soft.keccak_p a = ok (words (Spec.Keccak.keccakF1600 (state a)))) ∧
    (∀ (seed addr msg dst : Slice U8) (a : Adrs),
      seed.val.length = 16 → Wire.bytes addr = a.bytes →
      msg.val.length = 16 ∨ msg.val.length = 32 → dst.val.length = 16 →
      ∃ ws wa wm t perm out,
        slh_dsa.hashes.shake.load seed Lanes.zeroSeed = ok ws ∧
        ws.val = (seedWords (Wire.bytes seed)).val ∧
        slh_dsa.hashes.shake.load addr Lanes.zeroSeed = ok wa ∧
        slh_dsa.hashes.shake.load msg (if msg.val.length = 16 then Lanes.zeroNode else Lanes.zeroSeed) = ok wm ∧
        slh_dsa.hashes.shake.template (seedWords (Wire.bytes seed)) 2#usize
          (if msg.val.length = 16 then 2#usize else 4#usize) = ok t ∧
        keccak.backends.soft.keccak_p
          (words (Lanes.rateWords (Lanes.rateWords (lanes t, 2) wa 4) wm (msg.val.length / 8)).1) = ok perm ∧
        (∀ scratch : Array (Array U64 1#usize) 2#usize,
          slh_dsa.hashes.shake.first_block_6
            (rateColumns (Lanes.rateWords (Lanes.rateWords (lanes t, 2) wa 4) wm (msg.val.length / 8)).1) scratch =
            ok (firstColumns (state perm))) ∧
        slh_dsa.hashes.shake.store (Lanes.firstTwo (state perm)) dst = ok out ∧
        Wire.bytes out = if msg.val.length = 16
          then Spec.Fips205.F shake_128s (Wire.bytes seed) a (Wire.bytes msg)
          else Spec.Fips205.H shake_128s (Wire.bytes seed) a (Wire.bytes msg)) :=
  ⟨new_portable, keccak_soft_refines, Lanes.keccak_lanes_refines_fips205⟩

end SlhRelease
