import Release.Levels

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Fips205
open slh_dsa_gate_a.slh_dsa.hypertree.HypertreeParams.ht_verify
namespace SlhRelease
open Direct Sponge
set_option maxHeartbeats 120000
set_option maxRecDepth 5000

namespace Ht

theorem remaining (s : Suite) (seed : Bytes) (hs : Prepared s seed) (sig : Sig)
    (x : Node) (tree : U64) (leaf : U32) (n : Nat) (j : U32) (hj : j.val + n = 7)
    (r : Node) (t : U64) (l : U32) (u : Word) (v : Long)
    (e : stateAt seed sig x tree leaf j.val = (Split.bytes r,t.val / 512,t.val % 512)) :
    ∃ y, default_loop ⟨j,7#u32⟩ s sig t l u zero v zero zero zero zero r = ok y ∧
      Split.bytes y = (stateAt seed sig x tree leaf 7).1 := by
  induction n generalizing j r t l u v with
  | zero =>
    have done : default_loop.body s sig zero zero zero zero zero ⟨j,7#u32⟩ t l u v r = ok (.done r) := by
      rw [default_loop.body,Mono.range_next_u32,
        ite_eq_right (show ¬ j < 7#u32 by change ¬ j.val < 7;omega),bind_ok];rfl
    refine ⟨r,?_,?_⟩
    · unfold default_loop;rw [loop.eq_1];dsimp only;rw [done,bind_ok]
    · rw [show 7 = j.val by omega,e]
  | succ n ih =>
    have lt : j.val < 7 := by omega
    obtain ⟨k,hk,ek,_⟩ := Fors.range32 j 7#u32 lt
    obtain ⟨z,nt,nl,hz,ez⟩ := pass s seed hs sig x tree leaf j k lt hk r t l u v e
    rw [← ek] at ez
    obtain ⟨y,hy,ey⟩ := ih k (by omega) z nt nl ⟨j⟩ ⟨nt⟩ ez
    refine ⟨y,?_,ey⟩
    unfold default_loop at hy ⊢
    rw [loop.eq_1];dsimp only;rw [hz,bind_ok];exact hy

theorem compare_lists (xs ys : List U8) :
    Mono.eqList (fun x y : U8 => ok (x == y)) xs ys =
      ok (xs.map Wire.byte == ys.map Wire.byte) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      by_cases e : x = y
      · subst y
        simp [Mono.eqList,ih]
      · have ne : Wire.byte x ≠ Wire.byte y := by
          intro h
          apply e
          apply UScalar.eq_of_val_eq
          exact congrArg UInt8.toNat h
        simp [Mono.eqList,e,ne]

theorem compare (x y : Node) :
    Mono.partial_eq_eq x y = ok (Split.bytes x == Split.bytes y) :=
  compare_lists x.val y.val

theorem spec (seed : Bytes) (sig : Sig) (x : Node) (tree : U64) (leaf : U32) (root : Node) :
    htVerify shake_128s (Split.bytes x) (htBytes sig) seed tree.val leaf.val (Split.bytes root) =
      ((stateAt seed sig x tree leaf 7).1 == Split.bytes root) := by
  unfold htVerify
  change (let (n,_,_) := stateAt seed sig x tree leaf 7; n == Split.bytes root) = _
  cases stateAt seed sig x tree leaf 7 with
  | mk n t => cases t;rfl

end Ht

open Ht

/-- The first XMSS call, six further layers and the root comparison
compute exactly the Boolean result of FIPS 205 Algorithm 13. -/
theorem ht_verify_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed) (sig : Sig)
    (x : Node) (tree : U64) (leaf : U32) (root : Node) :
    slh_dsa.hypertree.HypertreeParams.ht_verify.default s x sig tree leaf root =
      ok (htVerify shake_128s (Split.bytes x) (htBytes sig) seed tree.val leaf.val (Split.bytes root)) := by
  obtain ⟨r,hr,er⟩ := level s seed hs sig x tree leaf 0#u32 (by decide) x tree leaf rfl
  obtain ⟨y,hy,ey⟩ := remaining s seed hs sig x tree leaf 6 1#u32 rfl r tree leaf zero ⟨tree⟩ er
  have init : slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default = ok (addr 0#u32 0#u64) := by
    rw [slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default,
      U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U64.Insts.CoreConvertIntoU64BigEndian.into,bind_ok]
    rfl
  erw [slh_dsa.hypertree.HypertreeParams.ht_verify.default,init,bind_ok,
    zerocopy.byteorder.U64BigEndian.set,bind_ok,Mono.ha_index_usize,read_element sig _ (by decide),
    bind_ok,hr,bind_ok,Mono.range_into_iter,bind_ok,typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.U32,
    hy,bind_ok,Ht.compare,ey,Ht.spec]

end SlhRelease
