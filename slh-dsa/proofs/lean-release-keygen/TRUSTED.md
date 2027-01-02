# SHAKE-128s release key generation

`SlhKeygenRelease.keygen_refines_fips205` in `Release/Keygen.lean` relates
the extracted Gate B `keygen` function to `Spec.Fips205.keyGenInternal`
(Algorithm 18). It takes three arbitrary 16-byte arrays: SK.seed, SK.prf
and PK.seed. Encoding the returned key gives the same pair of byte strings
(SK, PK) as the specification. No caller-supplied hash or tree laws are
required. The encodings are Lean observations of the returned fields.

`keygen_witness` also proves successful return of a key. The theorem
`keygen_48_refines_fips205` specializes this result to the three slices of
a single 48-byte array; `seed_parts` proves their concatenation is the
input. The extracted harness calls `SigningKey::slh_keygen_internal` and
`from_seed_parts`. The separate public `from_seed` slice wrapper is
compared on the fixture, not included in the extracted root.

## Reproduce

Use Lean 4.36.0, Charon `9e193f0317dacc822cc864c1798b117c70dcf7df`
and Aeneas `2e3d4488280bb8a95411db81019a7854a784861f` with the numbered
patches through 0043. The package expects the patched Lean backend at
`../.tools/aeneas/backends/lean` (see `../scripts/setup-aeneas-lean.sh`).
Use the patched monomorphic extractor and a clean local sponges checkout
at `af5e998942768da49ab1abc1f825842e049946a7`. Cache the Gate B Cargo
dependencies for offline resolution.

From this directory on x86-64 Linux:

```sh
export LEAN_NUM_THREADS=2
export CHARON=/path/to/charon
export AENEAS=/path/to/phase10-stdlib-aeneas
export SPONGES_DIR=/path/to/sponges
./extract.sh --check
lake --wfail build
python3 fixture.py
```

Omit `--check` to regenerate `Release/Types.lean` and `Release/Funs.lean`.
The script copies the Gate B harness to a temporary directory and substitutes
only the two local dependency paths in that copy. Charon starts at
`crate::keygen` with monomorphization and the release profile. Aeneas
uses `-lean-mono`; neither the LLBC nor the two generated Lean files are
edited. The package is standalone and does not change the suite registry.

## Interpretation and proof

- `TypesExternal` and `FunsExternal` supply concrete semantics for the
  three external types and 32 function signatures. These include numeric
  big-endian wrappers, byte views, array constructors and mutable row
  flattening. The two cached CPU feature decisions are initialized to
  false. The raw-pointer helpers and SIMD memory operations return failure.
  `Portable` proves that the five backend dispatches use their scalar
  branches. This interpretation does not cover feature discovery, concurrent
  cache updates, or execution on a selected SIMD backend.
- `Keccak`, `Parallel`, `Digest` and `Suite` connect the scalar permutation,
  one-column transposition, little-endian word I/O and precomputed seed
  templates to the shared Keccak and FIPS 205 definitions.
- `Prf` proves the indexed secret-seed batch, and `Chains` proves the
  scheduler and all 15 F applications for each of 280 entries. The extracted
  key generator uses these paths rather than a standalone F batch.
- `TStart`, `TWords`, `TMessage` and `TFinish` follow the WOTS public-key
  compression loop, including each permutation at the 17-word rate and
  the final padding. `Wots` groups the entries into eight rows of 35.
- `Lower` and `Upper` prove the two H specializations. `Level`, `Reduce`
  and `Xmss` compose three levels per subtree and six more over the 64
  subtree roots. `Tree` relates these indices to the recursive specification.
  `Root` follows the seed conversions and the construction of the key.
- `Release.lean` reports the axiom dependencies of the extracted root
  and public theorems. Private helpers are checked in their own modules.
  The executable checks below are not proof premises.

## Fixture

For seed bytes 00 through 2f, the expected encoded public key is
`202122232425262728292a2b2c2d2e2f89fd81fdbb5b94129b14761bdc6bf682`.
The secret-key encoding is the 48-byte seed followed by the last 16 bytes
of that public key. `Examples` specializes the witness to these inputs.
`Fixture` checks both specification outputs during elaboration.
`fixture.py` checks the release Gate B and public seed constructors against
a separate calculation using Python's SHAKE256.
