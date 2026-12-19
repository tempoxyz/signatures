# Trusted External Models (`MlDsaExtracted`)

Every external type in `TypesExternal.lean` and external function in `FunsExternal.lean` is a pure transparent Lean 4 definition (zero `axiom`, zero `sorry`). Each is listed below with its one-line justification:

## `TypesExternal.lean`
- `sponge_cursor.SpongeCursor`: Byte cursor position (`Nat`) for `sponge_cursor::SpongeCursor<136>` (SHAKE256 rate).
- `sponge_cursor.SpongeCursor_1`: Byte cursor position (`Nat`) for `sponge_cursor::SpongeCursor<168>` (SHAKE128 rate).
- `core.cell.UnsafeCell`: Single `u8` wrapper for `core::cell::UnsafeCell<Align1<u8>>` (only referenced by opaque `cpufeatures` storage).
- `core.array.iter.IntoIter`: Remaining list of `__m256i` values for `core::array::iter::IntoIter<__m256i, 8>`.
- `core.array.iter.IntoIter_1`: Remaining list of `[u8; 640]` arrays for `core::array::iter::IntoIter<&[u8; 640], 5>`.
- `core.array.iter.IntoIter_2`: Remaining list of `u32` values for `core::array::iter::IntoIter<u32, 256>`.

## `FunsExternal.lean`
- `core.core_arch.x86.avx._mm256_loadu_si256`: Loads a `__m256i` value from `ConstRawPtr __m256i` (currently single-element raw-pointer model; note `SliceI32.as_ptr` / `RawPtrConstI32.cast` below).
- `core.core_arch.x86.avx2._mm256_sub_epi32`: Intel SDM 8×32-bit lane-wise wrapping subtraction on `BitVec 256`.
- `core.core_arch.x86.avx2._mm256_sub_epi64`: Intel SDM 4×64-bit lane-wise wrapping subtraction on `BitVec 256`.
- `core.core_arch.x86.avx2._mm256_mul_epi32`: Intel SDM signed 32×32→64-bit multiplication on even lanes (0, 2, 4, 6) of `BitVec 256`.
- `core.core_arch.x86.avx2._mm256_srai_epi32`: Intel SDM 8×32-bit arithmetic right shift by 31 on `BitVec 256`.
- `core.core_arch.x86.avx2._mm256_srai_epi32_1`: Intel SDM 8×32-bit arithmetic right shift by 23 on `BitVec 256`.
- `core.core_arch.x86.avx2._mm256_blend_epi32`: Intel SDM 8×32-bit blend with `imm8 = 0b10101010` (even lanes from `a`, odd from `b`).
- `core.core_arch.x86.avx2._mm256_unpacklo_epi32` / `_mm256_unpackhi_epi32`: Intel SDM 128-bit lane-local 32-bit interleave low/high.
- `core.core_arch.x86.avx2._mm256_unpacklo_epi64` / `_mm256_unpackhi_epi64`: Intel SDM 128-bit lane-local 64-bit interleave low/high.
- `core.core_arch.x86.avx2._mm256_permute2x128_si256` (`0x20`) / `_1` (`0x31`): Intel SDM 128-bit lane permute selecting low/high halves.
- `core.slice.SliceI32.as_ptr` / `core.ptr.const_ptr.RawPtrConstI32.cast`: Stub raw-pointer cast for AVX2 `Lanes::factor` / `coefficients` (only on the `avx2` path; must be replaced by `CoreArch.bitcast` or memory-backed load before claiming AVX2 NTT equivalence).
- `ml_dsa.ntt.avx2_cpuid.{init_get, get}`: Runtime AVX2 CPUID probe modeled via `Aeneas.Std.target_feature_enabled "avx2"`.
- `I64.Insts.CoreConvertFromU32.from`: Lossless widening cast `u32 -> i64`.
- `I32.Insts.CoreOpsArith{Add,Sub}I32.{add,sub}` / `CoreOpsBitBitAndI32.bitand`: Standard `i32` checked add/sub and bitwise AND.
- `U64.Insts.CoreOpsBit{Not,BitAnd,BitXor}*`: Standard `u64` bitwise NOT, AND, XOR.
- `core.num.{U32,Usize}.trailing_zeros`, `core.num.U32.{ilog2, wrapping_neg}`, `core.num.U8.reverse_bits`: Standard Rust integer intrinsics.
- `core.panicking.panic_const.panic_const_shr_overflow`: Unconditional `fail .panic` matching Rust shift-overflow panic.
- `ctutils.choice.Choice.{select_u32, to_u8}`, `U32.Insts.CtutilsTraitsCt_{eq,gt}*`: Functional semantics of `ctutils` constant-time u32 comparison and selection.
- `core.hint.black_box{,_1,_2,_3}`: Identity optimization barrier on mutable array borrows.
- `SliceU8.Insts.CoreConvertAsMutSliceU8.as_mut`: Identity mutable slice reborrow.
- `signature.error.Error.new`: Unit error constructor for `signature::Error`.
- `Array*IntoIterator.into_iter`, `SharedSlice*IntoIterator.into_iter`, `core.slice.iter.{Iter,IterMut}.next*`, `core.iter.adapters.{take,zip,enumerate}.*`: Standard Rust slice/array/adapter iterator semantics.
- `MonoFromFn` instances (`canonicalize`, `ntt`/`avx2::load`, `avx2::ntt`, `avx2::coefficients`) & `hybrid_array.from_fn.*` (`canonicalize`, `avx2::store`, `NttMatrix::from_fn`): Monomorphized `core::array::from_fn` / `hybrid_array::Array::from_fn` array-initialization closures.
- `ArrayU8{1952,3309}.Insts.CoreConvertTryFromSharedSliceU8.try_from`: Exact slice-length check and copy into fixed-size `Array U8 N`.
- `hybrid_array.Array_*.split_ref`: Exact prefix/suffix split of fixed-size byte arrays (`1952 -> 32+1920`, `3309 -> 3248+61`, `3248 -> 48+3200`, `61 -> 55+6`).
- `ArrayElemBaseField256.Insts.CoreConvertAsRefArrayElemBaseField256.as_ref`: Identity `AsRef<[Elem; 256]>`.
- `sponge_cursor.SpongeCursor{,136,_1,_1168}.{default, clone, pos, absorb_u64_le, squeeze_read_u64_le}`: Exact FIPS 202 little-endian sponge byte absorption and squeezing at rate 136 (SHAKE256) and rate 168 (SHAKE128) calling the extracted `keccak_p_inline` permutation.
