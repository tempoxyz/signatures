# Aeneas patches

`scripts/setup-aeneas.sh` and `scripts/setup-aeneas-lean.sh` apply the numbered
`git format-patch` series in this directory one commit at a time (`git am`) on
top of upstream Aeneas `2e3d4488280bb8a95411db81019a7854a784861f`.

Each patch is self-contained (Lean stdlib models, `@[step]`/`@[simp]` specs,
and its corresponding entries in `src/extract/ExtractBuiltinLean.ml` /
`src/extract/ExtractBuiltin.ml`) so individual patches can be rebased onto new
upstream commits, dropped once upstreamed, or cherry-picked cleanly:

1. `0001-feat-std-checked-shifts-saturating_mul-div_ceil.patch` —
   `saturating_mul` for all integer types (plus unsigned saturating value
   lemmas), `checked_shl`/`checked_shr` for all 12 integer types, and
   `next_multiple_of` for all 6 unsigned integer types.
2. `0002-feat-std-narrowing-unsigned-TryFrom-and-Debug.patch` —
   `TryFrom` for every narrowing unsigned integer pair and
   `Debug for TryFromIntError`.
3. `0003-feat-std-drop-bool-then_some-Option-Result.patch` —
   Reject explicit `core::mem::drop` before extraction: a destructor can run
   user code. This is not a model of implicit drops. Model `bool::then_some`,
   `Option::{copied, cloned, as_ref,
   as_mut, and_then, map_or, map_or_else, ok_or_else, unwrap_or_else,
   unwrap_or_default}`, and `Result::{is_err, ok, err, as_ref, as_mut,
   and_then, unwrap_or_else, unwrap_or_default}`.
4. `0004-feat-std-slice-accessors-splits-and-chunks.patch` —
   `Slice::{first, first_mut, last, last_mut, split_first, split_first_mut,
   split_last, split_last_mut, split_at_checked, split_at_mut_checked}` and
   `Slice::{first_chunk, first_chunk_mut, last_chunk, last_chunk_mut,
   split_first_chunk, split_first_chunk_mut, split_last_chunk,
   split_last_chunk_mut, as_chunks, as_chunks_mut}`.
5. `0005-feat-std-Array-map-each_ref-and-each_mut.patch` —
   `Array::{map, each_ref, each_mut}`.
6. `0006-feat-std-Vec-slice-clear-truncate-and-pop.patch` —
   `Vec::{as_slice, as_mut_slice, clear, truncate, pop}`.
7. `0007-feat-std-Iterator-adapters-and-consumers.patch` —
   `Iterator` instances for `Zip`, `Rev`, `TakeWhile`, `Map`, `Chain`, `Skip`,
   `Copied`, and `Cloned`, plus `Iterator::{map, chain, skip, copied, cloned,
   fold, for_each, sum}`.
8. `0008-feat-std-slice-range-and-Vec-iterators.patch` —
   `Slice::{chunks, chunks_mut, chunks_exact_mut}`,
   `ChunksExactMut::into_remainder`, `IntoIterator` for `&mut [T]`, `&Vec<T>`,
   and `&mut Vec<T>`, and `DoubleEndedIterator` for `RangeInclusive`,
   `slice::Iter`, `Chunks`, and `ChunksExact`.
9. `0009-fix-lean-rename-locals-that-shadow-a-type-namespace.patch` —
   Lean-only renaming of a local variable whose name equals the leading
   namespace of an extracted type (`src/extract/ExtractBase.ml`). A Rust
   parameter `family: HashFamily` in the `family` module otherwise shadows that
   namespace, and `family.HashFamily.Sha2` stops elaborating; the local becomes
   `family1`.

### Remaining Aeneas trait-level boundary

Mutable-region iterators (`IterMut`, `ChunksMut`, `ChunksExactMut`) carry an
extra backward function on `next` and extract cleanly in direct `for` loops,
while chaining them through generic shared-only `Iterator` adapters (such as
`slice.iter_mut().enumerate()` or `a.iter_mut().zip(b.iter())`) remains a
trait-level Aeneas limitation because `Iterator::next` has a single signature.

## Applying, rebasing, and updating

`scripts/setup-aeneas.sh` (full OCaml + Charon build) and
`scripts/setup-aeneas-lean.sh` (Lean library only) clone Aeneas at the pinned
upstream commit into `.tools/aeneas` and apply `aeneas-patches/[0-9][0-9][0-9][0-9]-*.patch`
in sorted order via `git am`. Both scripts skip re-applying when the working
tree is clean and the recorded patch digest matches, and abort if
`.tools/aeneas` has unexported local edits or extra commits unless `CI` is set
or `FORCE_RESET=1` is passed.

Each patch includes its own `src/extract/ExtractBuiltinLean.ml` entries so
building Aeneas does not require Lean.

**Adding or editing a patch:**

```bash
cd .tools/aeneas
# Make changes, update src/extract/ExtractBuiltinLean.ml for that commit
# (or run (cd backends/lean && lake build && lake exe extract) and stage
# only the new entries for the commit), then commit:
git commit -m "feat(std): ..."
# Re-export the full numbered series:
rm -f ../../aeneas-patches/[0-9][0-9][0-9][0-9]-*.patch
git format-patch --no-signature --zero-commit -N \
  -o ../../aeneas-patches 2e3d4488280bb8a95411db81019a7854a784861f..HEAD
```

**Rebasing onto a newer upstream Aeneas commit (and dropping upstreamed patches):**

```bash
cd .tools/aeneas
git fetch origin
git rebase --onto <new-rev> 2e3d4488280bb8a95411db81019a7854a784861f
# Resolve any conflict per commit, then re-export and update rev= in
# scripts/setup-aeneas.sh and scripts/setup-aeneas-lean.sh:
rm -f ../../aeneas-patches/[0-9][0-9][0-9][0-9]-*.patch
git format-patch --no-signature --zero-commit -N \
  -o ../../aeneas-patches <new-rev>..HEAD
```
- `0010-feat-std-zeroize.patch`: models `zeroize::{Zeroize, ZeroizeOnDrop, DefaultIsZeroes}` and `[Z; N]` / `[Z]` `zeroize` natively in `Aeneas.Std.Zeroize` so `SigningKey::drop` translates with zero external files or axioms.
- `0011-feat-std-ctutils.patch`: models `ctutils::{Choice, CtEq, CtEqSlice}` (`[u8]::ct_eq` and `Choice::to_bool`) natively in `Aeneas.Std.Ctutils` so constant-time byte comparisons translate cleanly without hand-rolled loops or external files.
- `0012-feat-std-option-expect-mut.patch`: dispatches `Option<&mut T>::expect` and `Option<&mut T>::unwrap` to `core.option.Option.expect_mut` / `unwrap_mut` (returning `T × (T → Option T)`) so mutable `slice.get_mut(...).expect(...)` translates natively without silent `if let Some` fallbacks.

- `0013-feat-interp-allow-nested-shared-borrows-in-loops.patch`
  Allows loops over nested shared borrows (such as `for part in parts` on
  `&[&[u8]]`) by relaxing shared-loan checks from `has_borrows` to
  `has_mut_borrows`, supporting `AProjSharedBorrow` / `VSharedBorrow` in
  abstraction matching, updating parent references when merging abstractions,
  and clearing `parents` on merged shared-only `Loop` abstractions.
- `0014-feat-std-add-IteratorMut-trait-and-mutable-iterator-.patch`
  Adds the `core.iter.traits.iterator.IteratorMut` trait and backward-function
  models (`enumerate`, `zip`, `take`, `skip`, plus chained adapters) for
  mutable-region slice iterators (`IterMut`, `ChunksMut`, `ChunksExactMut`),
  dispatching mutable-region calls in `Extract.ml` / `ExtractTypes.ml` whenever
  the return type carries a backward arrow.
- `0015-fix-lean-emit-Bool-via-decide-for-scalar-comparisons.patch`
  Tracks `~in_prop` in `Extract.ml` so Lean scalar comparisons and negation
  stay `Prop` inside `if` conditions (zero diff on existing proofs) while
  emitting computational `decide (...)` (`Bool`) in value position.
- `0016-fix-lean-resolve-shadowed-submodule-references-via-n.patch`
  Prevents Lean submodule declarations (such as `sets.sha2_128s.api.keygen`)
  from shadowing crate-root targets (`api.keygen`): emits `nonrec def` for
  self-shadowing (preserving namespace-polymorphic CT copies) and qualifies
  sibling-shadowed references with the crate namespace.
- `0017-feat-std-add-core-arch-SIMD-value-types-and-core-arc.patch`
  Adds canonical little-endian `BitVec`-backed `structure` wrappers for the 9
  AArch64/x86-64 `#[repr(simd)]` types (`Aeneas.Std.CoreArch.Simd` and
  zero-Mathlib `Aeneas.Std.CoreArch.Raw.Simd`), `Clone`/`Copy` trait
  implementations, and the opt-in `-core-arch` Aeneas CLI flag so existing
  translations remain unchanged until opted in.
- `0018-feat-transmute-support-equal-width-SIMD-bitcast-tran.patch`
  Extends `CastTransmute` under `-core-arch` strictly for equal-byte-width
  `Copy` bitcasts between SIMD types, fixed-width integers, and fixed-size
  integer arrays, lowering to `CoreArch.bitcast`.
- `0019-feat-target-feature-structured-TargetFeature-gates-a.patch`
  Adds `Aeneas.Std.TargetFeature` (structured `Feature` enum,
  `TargetFeature.require` failing with `.undef`, one-way `ProbeSound`
  contract, and `mask_preserves_probe_sound` theorem) and splits
  comma-separated `#[target_feature(enable = "a,b")]` lists in
  `intro_target_feature_asserts`.
- `0020-feat-std-add-AArch64-and-x86-64-core-arch-intrinsic-.patch`
  Adds the shared `Aeneas.Std.CoreArch` intrinsic stdlib covering all 132 SIMD
  intrinsics used across `rust-pq` and its Lean proofs — 54 AArch64 (46 pure
  NEON/SHA-2/SHA-3 register + 8 `vld1*`/`vst1*` memory load/store) and 78
  x86-64 (69 pure SSE2/SSSE3/SSE4.1/SHA-NI/AVX2/AVX-512F/BW/VL register + 9
  AVX2/AVX-512 unaligned load, masked load/store, and signed gather) — with
  `@[step]` specs, zero-Mathlib executable `Raw` definitions validated by
  `tools/arch-cosim`, and pure-kernel equivalence proofs in `lean-hw/CoreArchBridge`.
- `0033-perf-aeneas-keccak-memory.patch`
  Bounds symbolic environments in straight-line evaluation and batches Lean
  let-binder traversals to reduce memory use during Keccak extraction.
- `0034-fix-interp-nested-shared-slice-loops.patch`
  Handles indexed traversal of a shared slice of message groups. The loop
  matcher recognizes identical nested, shared-only symbolic values and
  still checks the substitution. Distinct nested values and concrete
  mutable borrows remain unsupported on these paths.
- `0038-feat-interp-static-fn-pointer-calls.patch`
  Extends the function-item casts and arrow types in 0024 to symbolic calls
  through safe Rust function pointers. Each call instantiates fresh regions
  and uses the normal call abstractions. The supported signatures have owned
  results and flat arguments with at most one mutable reference. Loop joins
  require identical closed function types and still match value identities.
  This number is shared with the ML-DSA series, which also has 0036 and 0037.

Run the shared Rust/Lean controls from the repository root after building
the patched checkout and its Lean library:

```bash
AENEAS_ROOT="$PWD/slh-dsa/proofs/.tools/aeneas" \
  bash ml-dsa/proofs/aeneas-patches/test-calls.sh
```

The test runs with `-checks`, compares the generated functions with Rust's
array results and checks an assertion failure. A swapped-state proof must
fail, and a panicking explicit drop must be rejected without emitting Lean.
