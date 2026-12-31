# SLH-DSA Gate B

Lean 4.36.0, the shared [Spec](../../../proofs/Spec) package and the patched
Aeneas library. There are two different kinds of results:

- `Lemmas` and `SignCorrect` prove the mathematical sign/verify identity
  for all 12 FIPS 205 parameter sets. They do not concern Rust.
- The other modules concern the generated SHAKE-128s functions. Key generation,
  signing and positive-layer cache equivalence are **conditional**. Empty-cache
  equivalence needs no component hypothesis. Message randomization and hashing
  require SHAKE256 cursor absorption, first-block squeezing and Keccak-f[1600]
  correctness. See [the exact boundary](TRUSTED.md).

## Replay from the repository root

With the pinned Lean toolchain installed, provision the library and translators
once (skip setup if already provisioned):

```sh
sh slh-dsa/proofs/scripts/setup-aeneas-lean.sh
python3 -I -B ml-dsa/proofs/scripts/setup_charon_aeneas.py --proofs-dir slh-dsa/proofs
(cd slh-dsa/proofs/lean-gate-b && lake exe cache get)
```

Run the portable-backend tests and proof checks:

```sh
CARGO_TARGET_DIR=/var/tmp/slh-extract-target RUSTFLAGS='--cfg keccak_backend="soft"' \
  cargo test -p slh-dsa --lib --test known_answer_tests
python3 -I -B proofs/gate.py --suite slh-dsa-gate-b
python3 -I -B proofs/check_spec_link.py
```

The suite scans Lean sources, runs `extract-gate-b/extract.sh --check`,
builds the library and checks the types, definition cones and dependencies of
the theorems in [statements.json](statements.json). For an intentional source
update, run the extraction script without `--check` and review the generated
diff and the component boundary before repinning.

## Reading the results

The generated files are [Types.lean](SlhDsaGateB/Types.lean) and
[Funs.lean](SlhDsaGateB/Funs.lean). The [no_std harness](../extract-gate-b/src/lib.rs)
only calls the public Rust API. `alloc` is enabled for the cache.
The `Calls` record contains unsupported operations as typed parameters.
No implementation is supplied for them.
The proof is not about a native binary, a parallel backend or the other
11 parameter sets.

- [Permutation](SlhDsaGateB/Permutation.lean) and [Sponge](SlhDsaGateB/Sponge.lean)
  relate the extracted padding and SHAKE256 calls to `Spec.Keccak` under
  the sponge and permutation contracts. [Message](SlhDsaGateB/Message.lean) proves `PRFmsg` and
  `Hmsg` for arbitrary sequences of message fragments.
- [Primitives](SlhDsaGateB/Primitives.lean) covers seed loading and digest
  splitting. [RefinesFips](SlhDsaGateB/RefinesFips.lean) proves the framing
  and validation logic and states the remaining component hypotheses.
- [ForsNode](SlhDsaGateB/ForsNode.lean) proves the portable node recursion
  for all valid FORS nodes, conditional on the three address-dependent hashes.
- [CacheAndParallel](SlhDsaGateB/CacheAndParallel.lean) covers cache dimensions,
  public-key binding, empty caches and dispatch. [Agreement](SlhDsaGateB/Agreement.lean)
  compares the two generated hypertree loops under per-layer path, evaluation
  and root conditions. No parallel signing theorem is claimed.
