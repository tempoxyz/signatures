import Digest256.Read
import Slhdsa.Proofs.Platform
open Aeneas Aeneas.Std Result
namespace slhdsa.X86.Digest
open DigestRust.sha256.x86.avx512
open _root_.core.core_arch.x86

def laneBlock {L : Usize} (rows : Slice (Array U8 L)) (j : Fin 16) (off : Nat) :=
  if j.val < rows.length then (bytes rows.val[j.val]!.val).slice off (off+64) else []

theorem word_at {L : Usize} (rows : Slice (Array U8 L)) (j : Fin 16) (off k : Nat)
    (hoff : off+64 ≤ L.val) (hk : k < 16) :
    laneWord rows j (off+4*k) = Spec.SHA256.word (laneBlock rows j off) (4*k) := by
  unfold laneWord laneBlock
  split
  · have len : (bytes rows.val[j.val]!.val).length = L.val := by simp
    have get (t : Nat) (ht : t < 64) :=
      List.getElem!_slice off (off+64) t (bytes rows.val[j.val]!.val) (by omega)
    simp (disch := omega) only [Spec.SHA256.word,get,Nat.add_assoc]
  · simp [Spec.SHA256.word,List.getElem!_eq_getElem?_getD]; rfl

theorem words_spec (N L : Usize) (rows : Slice (Array U8 L)) (mask : U16) (stride : __m512i) (off : Usize)
    (hm : Mask mask rows.length) (hs : Stride stride L.val) (hn : 0 < rows.length) (hoff : off.val+64 ≤ L.val) :
    core.array.from_fn 16#usize (key_digests.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize__m512i N L)
      (mask,stride,rows,off,Store.control) ⦃ w => ∀ k, k < 16 → ∀ j : Fin 16,
        w.val[k]! j = Spec.SHA256.word (laneBlock rows j off.val) (4*k) ⦄ := by
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! 16#usize
    (key_digests.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize__m512i N L) _
    (fun k v => ∀ j : Fin 16, v j = laneWord rows j (off.val+4*k))
    (fun k hk => read_spec N L rows mask stride off k hm hs hn hk hoff))
  intro a ha k hk j
  simpa only [Array.getElem!_Nat_eq, word_at _ _ _ _ hoff hk] using ha k hk j

theorem constants : ∀ i : Fin 64, (DigestRust.sha256.K.val[i.val]!).bv = Spec.SHA256.K[i.val]! := by
  unfold DigestRust.sha256.K Spec.SHA256.K
  decide



end slhdsa.X86.Digest
