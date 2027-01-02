import Release.Arithmetic

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.signing ml_dsa.signing.ExpandedSigningKeyMlDsa87
open core.iter.adapters.step_by.StepBy.Insts.CoreIterTraitsIteratorIterator
namespace MlRelease87.Signing
set_option maxHeartbeats 900000

abbrev Iter := core.iter.adapters.step_by.StepBy (core.ops.range.RangeInclusive U16)

def nonce (i : Nat) : U16 := ⟨BitVec.ofNat 16 (7*i)⟩

/-- The terminal iterator has consumed the final complete set of 7 nonces. -/
def atAttempt (i : Nat) : Iter :=
  ⟨⟨nonce (min i 9361),65529#u16,decide (9362 ≤ i)⟩,7#usize⟩

theorem nonces_start : signing_nonces = ok (atAttempt 0) := by
  unfold signing_nonces typenum.uint.UInt_17.Insts.TypenumMarker_traitsUnsigned.U16
    typenum.uint.UInt_17.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [lift,bind_ok,core.ops.range.RangeInclusive.new]
  rfl

theorem nonce_val (i : Nat) (hi : i < 9362) :
    (nonce i).val = 7*i ∧ (nonce i).val + 6 < 65536 := by
  change (BitVec.ofNat 16 (7*i)).toNat = _ ∧ (BitVec.ofNat 16 (7*i)).toNat + 6 < _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem nonces_next (i : Nat) (hi : i < 9362) :
    next (atAttempt i) = ok (some (nonce i),atAttempt (i+1)) := by
  have e := (nonce_val i hi).1
  have le : ¬ nonce i > 65529#u16 := by
    change ¬ 65529 < (nonce i).val
    omega
  have ne : ¬ 9362 ≤ i := by omega
  simp only [next,atAttempt,Nat.min_eq_left (show i ≤ 9361 by omega),ne,decide_false,
    le,Bool.false_or,Bool.false_eq_true,↓reduceIte,e,show (7#usize).val = 7 by rfl,
    show (65529#u16).val = 65529 by rfl]
  by_cases last : i = 9361
  · subst i; rfl
  · have notLast : ¬ 7*i+7 > 65529 := by omega
    rw [ite_eq_right notLast,Nat.min_eq_left (by omega : i+1 ≤ 9361),
      decide_eq_false (by omega : ¬ 9362 ≤ i+1)]
    rw [show 7*i+7 = 7*(i+1) by omega]; rfl

theorem nonces_end : next (atAttempt 9362) = ok (none,atAttempt 9362) := by rfl

theorem rejection_limit (sk : ExpandedSigningKey) (ss : ml_dsa.crypto.ShakeState)
    (mu seed : Array U8 64#usize) (w : module_lattice.algebra.Vector_1)
    (p : Option ml_dsa.sampling.MaskPool) :
    try_raw_sign_mu_loop ss (atAttempt 9362) sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed w p = ok (.Err ()) := by
  have exhausted : try_raw_sign_mu_loop.body ss sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed (atAttempt 9362) w p = ok (.done (.Err ())) := by
    rw [try_raw_sign_mu_loop.body,nonces_end,bind_ok]
    change Std.bind signature.error.Error.new _ = _
    rw [signature.error.Error.new,signature.error.Error.Insts.CoreDefaultDefault.default,bind_ok]
  unfold try_raw_sign_mu_loop
  rw [loop.eq_1]; dsimp only
  rw [exhausted,bind_ok]

end MlRelease87.Signing
