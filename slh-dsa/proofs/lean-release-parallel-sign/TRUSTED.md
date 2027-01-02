# SHAKE-128s parallel signing (release MIR)

## Results

The statements in [Equivalence.lean](Release/Equivalence.lean) bind the
map to `SlhParallel.production`, not an arbitrary worker.

- `SlhParallel.parallel_sign_eq_sign` equates the complete return values
  of both Gate B roots for every typed SHAKE-128s signing key, message,
  context and optional randomness slice. This includes rejected inputs:
  contexts longer than 255 and explicit randomness other than 16 bytes.
- `SlhParallel.parallel_sign_refines_signInternal` proves success and
  agreement with Algorithm 19 on the framed message for accepted inputs.
  `SlhParallel.parallel_sign_refines_fips205` covers Algorithm 22, including
  context rejection, for absent or 16-byte randomness.
- `SlhParallel.parallel_signature_bytes` gives equality and the length
  7,856 for successful signatures. [Encoding.lean](Release/Encoding.lean)
  proves that the encoding determines the entire signature record.

[Entry.lean](Release/Entry.lean) reduces the generated public call to
the digest-dependent schedule. [Jobs.lean](Release/Jobs.lean) composes
the FORS worker, layer coordinates, low siblings, height-five subtree
jobs, upper path reductions and WOTS chain table workers with the actual
collectors. Each segment of submitted jobs is related pointwise to its
outputs, and the collector consumes precisely that segment, leaving its
suffix untouched. The portable serial proofs adapted from the release
signing package are checked here against the serial root in the same
translation. No correctness theorem for another extraction is imported.
[Audit.lean](Audit.lean) checks the two roots, worker, concrete binding
and every library theorem, allowing only `propext`, `Classical.choice`
and `Quot.sound`.

## Replay

Use Lean 4.36.0 and the same x86-64 Linux toolchain for regeneration:
Charon `9e193f0317dacc822cc864c1798b117c70dcf7df`, Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` with the numbered patches
through 0043 (including the call-class patch from the ML-DSA series), and sponges
`af5e998942768da49ab1abc1f825842e049946a7`. Cache the Gate B Cargo
dependencies before the offline update.

```sh
export SPONGES_DIR=/path/to/sponges
export CHARON=/path/to/charon
export AENEAS=/path/to/phase10-stdlib-aeneas
export LEAN_NUM_THREADS=2
./extract.sh --check
../scripts/setup-aeneas-lean.sh
mkdir -p .lake
ln -s "$(realpath ../.tools/aeneas/backends/lean)" .lake/aeneas
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The script copies the Gate B harness and its lockfile into a disposable
directory, changes only dependency paths there and enables `parallel`. Both
`parallel_sign` and `sign` come from that same release build. There is no
SLH component exclusion, target feature override, or rewrite of Rust, LLBC
or generated Lean. Without `--check`, the script installs the generator's
`Types.lean` and `Funs.lean`. This is not the workspace's other locked Keccak
revision or a machine-code proof.

## Interpretation

- The allocator type is retained and rooted explicitly. This keeps vector
  methods monomorphic at the library boundary; hiding the allocator tries
  to filter two absent generic arguments to `Vec::push`. The logical vector
  is Aeneas's bounded slice. Capacity, allocation failure and destructors
  are not modeled.
- Rayon 1.12.0's iterator and map records are translated. The three library
  operations are interpreted as a slice view, pairing the iterator with its
  captured callback, and replacing the destination with the results in
  index order. The generated function is parameterized using
  `-lean-call-class`. The map closure is represented by its three captures.
  [Worker.lean](Release/Worker.lean) supplies the call to the generated
  `run_job` with the captured hash suite, seed and FORS address, as in
  `parallel_sign.rs:412`. This forwarding convention is part of the
  interpretation, not a separate proof of Rust closure dispatch.
  `Indexed.run_eq_map` shows that any binary partition into
  contiguous chunks with left-before-right concatenation has the same
  result as a single traversal. This uses the indexed collection contract,
  not a translation of Rayon's scheduler, worker threads, raw writes, or
  panic propagation. Translating the scheduler itself fails in Aeneas
  at `rayon/src/iter/plumbing/mod.rs:406–433`.
- The CPU feature cells are initialized to the portable decision. SIMD
  memory intrinsics and pointer operations fail rather than synthesize hash
  outputs. The proof does not cover runtime detection, concurrent writes
  to the feature cells or execution on SIMD paths.
- The other library adapters supply byte views, checked conversions,
  big-endian words, array construction and flattening, iterator updates,
  and the missing dictionaries for conversion errors, unwrap and optional
  randomness. The erased callback environments are interpreted at their
  concrete call sites, including the 16-byte length check, WOTS table
  initialization and digit-based row selection. The numeric shapes used
  for otherwise ambiguous default arrays are nine XMSS nodes and 35
  chain counters. Input keys are typed records. Signature bytes are the
  FIPS layout of the fields, not the output of a translated Rust writer.

## Byte-level plan

`SlhParallel.Plan.internal_eq` and `framed_eq` are about the byte-level
job plan, independently of the extraction. The plan splits heights 5–8
into groups of 1, 2, 4 and 8 height-five roots, reduces them in pairs,
and appends them to the five low siblings. The 35 WOTS rows are prepared
without the message. The layer consumer selects a column for each digit
and climbs from the precomputed public key, not from a newly recovered
one. The proof relates the two ways of computing each next message and
then the seven-layer fold, FORS bytes, framing and context rejection to
`Spec.Fips205.signInternal` and `Spec.Fips205.sign`.
