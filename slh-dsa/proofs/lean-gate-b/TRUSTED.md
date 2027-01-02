# SHAKE-128s translation and proof boundary

## Inputs and replay

[The harness](../extract-gate-b/src/lib.rs) depends on the workspace's
`slh-dsa` by path, with only `alloc` enabled by default. It calls the
three-part `slh_keygen_internal`, `try_sign_with_context`, `precompute_hypertree` and
`try_sign_with_cache_and_context`. It does not duplicate their algorithms.
[The script](../extract-gate-b/extract.sh) selects the portable Keccak
backend. It **does not set the Aeneas configuration flag**. In particular
the original batched SLH code, not an alternative scalar implementation,
is on the Rust call path. SHA2, Rayon, other backends and native machine
code are outside the default drift check. The optional `parallel` feature
adds a separate diagnostic root for the production Rayon signer.

The CI check regenerates both Lean files and compares a second manifest
covering every Rust source file in `slh-dsa/src`. A manifest match does
not show that an untranslated body is correct. The check trusts the pinned
tools and these mechanical compatibility steps:

- [vec_decls.py](../extract-gate-b/vec_decls.py) registers missing nested
  vector types in the declaration order. It renames two bodyless library
  symbols for monomorphic vector push and length. No bodies are changed.
- [normalize.py](../extract-gate-b/normalize.py) normalizes paths, resolves
  the SHAKE namespace, restores erased method dictionaries and reconnects
  the five generated error-mapping and randomness-check closures. It binds
  vector operations, inclusive range iteration, comparison, conversion,
  formatting and cloning to library operations. For the two sponge calls,
  it restores parentheses around the permutation argument in the external
  template after checking both generated closure binders and call sites.
- For `lookup_auth_and_root`, the monomorphic backend printed `Option Unit`
  even though the success branch constructs a pair and the caller destructures
  the pair. The normalizer restores that result type (nine 16-byte siblings
  and a 16-byte root) after checking both sites.
- The normalizer reads the signatures of missing component bodies from
  Aeneas's template. It checks the exact set of names, bundles their types
  into `Calls` and passes this parameter through their callers in dependency
  order. No function, implementation or equation for any such call is supplied.
  These repairs are trusted bindings, not a verified compiler pass.

## Rust path

The public seed, addresses and messages share the indexed little-endian
word loader (`load`). The lane kernels and the batch verifier also share
the output store and Keccak dispatch helpers. PRFmsg and Hmsg feed the same fragment
absorber. Both loops use indexed ranges over shared slices, with constant
stack depth. Patch 0034 fixes two failures at the loop head: a shared
reference reached the mutable-loan search in `InterpBorrows`, and
`InterpMatchCtxs` rejected an unchanged nested shared slice. The latter
exception requires the same symbol and type with no mutable borrows.
The plain and cached signers fill fixed-size XMSS signature arrays directly.
Cache hits move the returned path into the slot. There is no intermediate
Option array, clone-and-collect pass or separate signing implementation.

## Remaining component parameters

The precise types are at the start of [Funs.lean](SlhDsaGateB/Funs.lean).
All results quantify over the components they use.

- **SHAKE256 sponge and Keccak:** `absorb_u64_le`, `squeeze_read_u64_le`
  and `keccak_p`. Direct translation of `sponge-cursor` 0.1.0 fails in
  Aeneas on function pointers (`src/lib.rs:119,199`), raw-pointer
  dereferences (`src/u64_le_utils.rs:39,93`), an internal error in
  `absorb_full` (lines 19–22) and unsupported nested borrows in
  `squeeze_read_full` (lines 71–73). Only the two cursor methods are
  excluded from that crate. The cursor representation, initialization,
  position check, SHAKE update, padding, finalization, callback dispatch and
  fragment traversal are generated. No Lean implementation replaces the
  two cursor methods. The portable permutation remains a separate component;
  patch 0033 reduces translation costs but does not prove the permutation.
- **SHAKE address-dependent hashes:** `prf_sk`, `f`, `h`, `h_1`, `h_many`.
  The two single-pair specializations use FORS and XMSS addresses. The
  batched cache operation takes the generated closure environment. Backend
  dispatch uses function pointers. The batch owns the address it updates.
- **WOTS+:** `wots_pk_gen_many`, `wots_sign`, `wots_pk_from_sig`. These
  depend on parallel chain and hash operations.
- **XMSS:** `xmss_subtree`, `xmss_node_bottom_up`, `xmss_auth_path`.
  The node dispatcher, signature assembly and reconstruction loop are
  translated. Their batch helpers return ordered pairs of child values.
- **FORS:** `fors_subtree`, `fors_node_bottom_up`, `fors_pk_from_sig`.
  The secret index and address calculation, leaf, recursive dispatcher
  and signing loops are translated. The independent tree batches read
  each authentication node inside the callback.

In particular, neither message hash nor either hypertree signer is a field
of `Calls`. A generated caller is **not** a translation of the callees
listed above. Additional proofs and translations are needed before these
results establish unconditional implementation refinement.

## What is proved

- `new_from_pk_seed_spec` establishes successful initialization and exact
  seed loading. `ShakeSuiteInv` also requires the actual initialized state,
  including its precomputed templates. `keygen_refines_fips` requires
  `XmssRootCorrect` for the bottom-up top-tree root. `xmss_root_dispatch`
  establishes the selection of that branch without a component hypothesis.
- [ForsNode](SlhDsaGateB/ForsNode.lean) proves `fors_node_refines_fips` for
  every valid node in all 14 height-12 trees at layer zero. It uses only
  the PRF, F and H contracts in `ForsHashCorrect`. The generated lane-count
  check returns false on the portable backend, so neither FORS batch
  operation needs a correctness hypothesis here. This does not prove
  FORS signature assembly or public-key recovery.
- `prf_msg_refines_fips` and `h_msg_refines_fips` assume
  `Sponge.Shake256Correct`. The permutation must agree with
  `Spec.Keccak.keccakF1600` on all 25-lane states. With a correct callback,
  absorption must agree with the Spec byte fold for any valid cursor and
  input, and the first squeeze from a fresh reader must agree for outputs
  shorter than 136 bytes. The proofs compose those contracts across arbitrary
  fragments and use 16- and 30-byte outputs. Digest splitting establishes
  the 54-bit tree and 9-bit leaf bounds.
- `raw_sign_refines_fips` and `sign_refines_fips` require `SignComponents`:
  the sponge and permutation contracts, FORS signing and recovery, and the sequential
  hypertree result. Message framing, invalid context and invalid randomness
  handling do not require these hypotheses.
- `cached_sign_eq_plain_zero` needs only the result of zero-layer
  precomputation, proved in `precompute_zero`. For arbitrary layers,
  `hypertree_agreement` compares both generated loops, including the final
  root check, assuming `CacheLayersValid`. That predicate requires successful
  WOTS+ signing, authentication-path computation and root reconstruction
  at reachable coordinates. A lookup must miss or supply the computed path
  and root; on a top-layer hit the root must match the key.
  `cached_sign_eq_plain` also requires successful precomputation;
  `cached_sign_refines_fips` additionally needs `SignComponents`. The proofs
  do not establish that positive-layer construction terminates, fits in memory
  or establishes those path and root conditions. Key-field binding alone
  does not establish them.
- The public outputs are observed through field-to-byte representations
  using the FIPS 205 layouts. The Rust byte writers are not proved here.
  Randomness is absent (default PK.seed) or exactly 16 bytes; other lengths
  have separate rejection theorems. The all-parameter-set signing identity
  in `SignCorrect` is entirely about the shared mathematical specification.

## Library bindings

[TypesExternal](SlhDsaGateB/TypesExternal.lean) represents big-endian
zerocopy U32/U64 fields by numeric values.
[FunsExternal](SlhDsaGateB/FunsExternal.lean) provides transparent library
adapters for slices and arrays, checked conversions, endian setters, value
clones, trailing zero count, Option branching, inclusive range iteration
and unit-error formatting. The unreachable branch of the cursor position
check returns an undefined-behavior error; the padding proof establishes
that a valid cursor never takes that branch.

These library semantics and propositional hypotheses are separate from
the kernel dependency check, which permits only `propext`, `Classical.choice`
and `Quot.sound`.

## Release extraction without component exclusions

Run the independent release probes from this directory:

```sh
../extract-gate-a/extract.sh --probe keygen
../extract-gate-a/extract.sh --probe sign
../extract-gate-a/extract.sh --probe parallel_sign
```

These probes use the Gate B harness without the portable-backend override,
component exclusions or compatibility edits. The diagnostics below refer to
the locked Keccak revision (`1804aac5`) and the suite's Aeneas toolchain.
Charon emits the production bodies, but that configuration does not complete
their translation. The default Gate B check above remains a separate open module.

[Gate A's release lane proofs](../lean-gate-a/TRUSTED.md#shake-128s-release-lane-operations)
use the locked library directly and need no alternative Keccak revision.

The key-generation probe reaches `wots_pk_gen_many`, `f_chains` and
`t_many`. The indexed word loader and the seed loop in `TMany::run`
no longer cause join or fixed-point errors. The first failure is the
indirect call in `first_block`, not the acquisition of the backend:

```text
[Error] Function pointers are not supported yet
Source: '<repo>/slh-dsa/src/hashes/shake.rs', lines 84:4-84:60
Compiler source: interp/InterpStatements.ml, line 1324
```

Continuing diagnostics on the same release path without `-abort-on-error`
reports the same error for `permute_lanes` (89:4-89:35) and
`advance_chains` (99:4-103:5). These are calls through Keccak's
`get_par_f1600_lanes` and `get_par_f1600_first_block_iter` results.
The dependency also reports the following errors (paths relative to
`keccak/src/` at `1804aac5`):

| Source span | Aeneas error | Compiler source |
|---|---|---|
| `backends.rs:136:12-136:51`, `backends.rs:162:16-162:35` | Function pointers are not supported yet | `interp/InterpStatements.ml:1324` |
| `backends.rs:109:16-111:17` | Could not compute a loop fixed point in 2 iterations | `interp/InterpLoopsFixedPoint.ml:158` |
| `backends/x86/times8.rs:273:4-276:5`, `backends/x86/times4.rs:316:4-319:5` | Could not match the contexts | `interp/InterpJoin.ml:1571` |
| `backends/x86/times8.rs:308:4-314:5` | Unimplemented: found a loan and its corresponding borrow in the same region abstraction (this can happen in some situations involving the 'static lifetime) | `interp/InterpReduceCollapse.ml:781` |

The separate `sign` probe now gets past FORS recovery and stops at the
same sponge callback as verification:

```text
[Error] Function pointers are not supported yet
Source: '<cargo-registry>/sponge-cursor-0.1.0/src/lib.rs', lines 119:12-119:25
Compiler source: interp/InterpStatements.ml, line 1324
```

The parallel signer collects indexed jobs in submission order with
`collect_into_vec`. It borrows the result slots, copying only the FORS
signatures, nodes and public keys needed for assembly. WOTS+ tables stay
in their original slots. The fallible layer collector and the root walk
are separate functions. Charon finds `try_sign_parallel_with_context`, `run_job` and
`fors_pk_from_sig`. The probe now passes loop preprocessing and stops at
the Keccak dispatch type:

```text
[Error] Internal error: please file an issue
Source: '<cargo-git>/keccak/src/lib.rs', lines 67:0-67:17
Compiler source: llbc/TypesAnalysis.ml, line 400
```

Neither the probes nor the default drift check discharge `XmssRootCorrect`,
`SignComponents` or `CacheLayersValid`.
