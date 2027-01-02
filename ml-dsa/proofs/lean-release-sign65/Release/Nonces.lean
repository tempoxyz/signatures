import Release.Arithmetic

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.signing ml_dsa.signing.ExpandedSigningKeyMlDsa65
open core.iter.adapters.step_by.StepBy.Insts.CoreIterTraitsIteratorIterator
namespace MlRelease65.Signing
set_option maxHeartbeats 900000

abbrev Iter := core.iter.adapters.step_by.StepBy (core.ops.range.RangeInclusive U16)

def nonce (i : Nat) : U16 := ⟨BitVec.ofNat 16 (5*i)⟩

/-- The terminal iterator has consumed the final complete set of 5 nonces. -/
def atAttempt (i : Nat) : Iter :=
  ⟨⟨nonce (min i 13106),65531#u16,decide (13107 ≤ i)⟩,5#usize⟩

theorem nonces_start : signing_nonces = ok (atAttempt 0) := by
  unfold signing_nonces typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.U16
    typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [lift,bind_ok,core.ops.range.RangeInclusive.new]
  rfl

theorem nonce_val (i : Nat) (hi : i < 13107) :
    (nonce i).val = 5*i ∧ (nonce i).val + 4 < 65536 := by
  change (BitVec.ofNat 16 (5*i)).toNat = _ ∧ (BitVec.ofNat 16 (5*i)).toNat + 4 < _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem nonces_next (i : Nat) (hi : i < 13107) :
    next (atAttempt i) = ok (some (nonce i),atAttempt (i+1)) := by
  have e := (nonce_val i hi).1
  have le : ¬ nonce i > 65531#u16 := by
    change ¬ 65531 < (nonce i).val
    omega
  have ne : ¬ 13107 ≤ i := by omega
  simp only [next,atAttempt,Nat.min_eq_left (show i ≤ 13106 by omega),ne,decide_false,
    le,Bool.false_or,Bool.false_eq_true,↓reduceIte,e,show (5#usize).val = 5 by rfl,
    show (65531#u16).val = 65531 by rfl]
  by_cases last : i = 13106
  · subst i; rfl
  · have notLast : ¬ 5*i+5 > 65531 := by omega
    rw [ite_eq_right notLast,Nat.min_eq_left (by omega : i+1 ≤ 13106),
      decide_eq_false (by omega : ¬ 13107 ≤ i+1)]
    rw [show 5*i+5 = 5*(i+1) by omega]; rfl

theorem nonces_end : next (atAttempt 13107) = ok (none,atAttempt 13107) := by rfl

theorem rejection_limit (sk : ExpandedSigningKey) (ss : ml_dsa.crypto.ShakeState)
    (mu seed : Array U8 64#usize) (w : module_lattice.algebra.Vector_1)
    (p : Option ml_dsa.sampling.MaskPool) :
    try_raw_sign_mu_loop ss (atAttempt 13107) sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed w p = ok (.Err ()) := by
  have exhausted : try_raw_sign_mu_loop.body ss sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed (atAttempt 13107) w p = ok (.done (.Err ())) := by
    rw [try_raw_sign_mu_loop.body,nonces_end,bind_ok]
    change Std.bind signature.error.Error.new _ = _
    rw [signature.error.Error.new,signature.error.Error.Insts.CoreDefaultDefault.default,bind_ok]
  unfold try_raw_sign_mu_loop
  rw [loop.eq_1]; dsimp only
  rw [exhausted,bind_ok]

end MlRelease65.Signing
