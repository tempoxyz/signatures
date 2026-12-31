# Trusted External Models (`SlhDsaExtracted`)

Every external type in `TypesExternal.lean` and external function in `FunsExternal.lean` is a pure transparent Lean 4 definition (zero `axiom`, zero `sorry`). Each is listed below with its one-line justification:

## `TypesExternal.lean`
- `core.array.iter.IntoIter` / `IntoIter_1`: Remaining list of `&[u8]` slices for `core::array::iter::IntoIter<&[u8], {1, 2}>`.
- `zerocopy.byteorder.{U32, U64}`: Big-endian `u32` / `u64` wrapper with `MonoFrom` instances for FIPS 205 ADRS fields.
- `sponge_cursor.SpongeCursor`: Byte cursor position (`Nat`) for `sponge_cursor::SpongeCursor<136>` (SHAKE256 rate).

## `FunsExternal.lean`
- `ArraySharedSliceU8{1,2}.Insts.CoreIterTraitsCollectIntoIterator.into_iter` & `core.array.iter.IntoIter{,_1}.next`: Standard fixed-array iterator over 1 or 2 byte slices.
- `SharedArrayU6424.Insts.CoreIterTraitsCollectIntoIterator.into_iter` & `core.slice.iter.Iter.next`: Standard iterator over the 24 Keccak round constants.
- `SharedSliceU8.as_ref`, `ArrayU816.as_ref`, `hybrid_array.Array_11*.from_slice`: Slice/array conversion helpers (`from_slice` panics iff length != 21).
- `{Usize,U64,U8}.Insts.CoreConvertTry{Into,From}*.try_{into,from}`: Checked narrowing integer conversions matching Rust `TryFrom`.
- `U64.Insts.CoreOpsBit{Not,BitAnd,BitXor}*`: Standard `u64` bitwise NOT, AND, XOR.
- `core.fmt.Arguments.from_str_nonconst`: Formatting argument stub (only reachable on `fail .panic` paths).
- `zerocopy.byteorder.{U32,U64}BigEndian.set`, `CoreCloneClone.clone`, `zerocopy.IntoBytes.as_bytes{,_1,_2,_3,_4}.default`: Exact 32-byte big-endian serialization of the 5 FIPS 205 ADRS structs (`ForsRoots`, `ForsTree`, `WotsPk`, `HashTree`, `WotsHash`).
- `sponge_cursor.SpongeCursor{,136}.{default, pos, absorb_u64_le, squeeze_read_u64_le}`: Exact FIPS 202 little-endian sponge byte absorption and squeezing at rate 136 (SHAKE256) calling the extracted `keccak_p_inline` permutation.
