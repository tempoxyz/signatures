import Leaf256.Input
open Aeneas Aeneas.Std Result
namespace slhdsa.X86.Leaf
open LeafRust.sha256.x86.avx512

theorem constants : ∀ i : Fin 64, (LeafRust.sha256.K.val[i.val]!).bv = Spec.SHA256.K[i.val]! := by
  unfold LeafRust.sha256.K Spec.SHA256.K
  decide

end slhdsa.X86.Leaf
