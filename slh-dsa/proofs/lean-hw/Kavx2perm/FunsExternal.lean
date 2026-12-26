module
public import Kavx2perm.Types
public import Kavx2.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace Kavx2permRust
open core.core_arch.x86
def core.core_arch.x86.avx._mm256_setr_epi64x (e0 e1 e2 e3 : I64) : Result __m256i :=
  ok fun j => if j.val = 0 then e0.bv else if j.val = 1 then e1.bv else if j.val = 2 then e2.bv else e3.bv
def core.core_arch.x86_64.avx._mm256_extract_epi64 (i : I32) (v : __m256i) : Result I64 :=
  if h : i.bv.toNat < 4 then ok ⟨v ⟨i.bv.toNat, h⟩⟩ else fail .undef
-- Both extraction units contain the same Rust struct. Convert its two fields directly.
def native (a : Array shake256.parallel.avx2.V 25#usize) : Array Kavx2Rust.shake256.parallel.avx2.V 25#usize :=
  Array.from (a.val.map fun x => ⟨x.lo,x.hi⟩) (by simp)
def localRows (a : Array Kavx2Rust.shake256.parallel.avx2.V 25#usize) : Array shake256.parallel.avx2.V 25#usize :=
  Array.from (a.val.map fun x => ⟨x.lo,x.hi⟩) (by simp)
def shake256.parallel.avx2.round (a : Array shake256.parallel.avx2.V 25#usize) (rc : U64) := do
  let r ← Kavx2Rust.shake256.parallel.avx2.round (native a) rc
  ok (localRows r)
end Kavx2permRust
