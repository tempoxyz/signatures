module
public import Kavx2.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace Kavx2Rust.core.core_arch.x86
def avx._mm256_set1_epi64x (x : I64) : Result __m256i := ok fun _ => x.bv
def avx2._mm256_xor_si256 (a b : __m256i) : Result __m256i := ok fun j => a j ^^^ b j
def avx2._mm256_or_si256 (a b : __m256i) : Result __m256i := ok fun j => a j ||| b j
def avx2._mm256_andnot_si256 (a b : __m256i) : Result __m256i := ok fun j => (~~~(a j)) &&& b j
def avx2._mm256_slli_epi64 (imm : I32) (a : __m256i) : Result __m256i := ok fun j => a j <<< imm.bv.toNat
def avx2._mm256_srli_epi64 (imm : I32) (a : __m256i) : Result __m256i := ok fun j => a j >>> imm.bv.toNat
end Kavx2Rust.core.core_arch.x86
