# ML-DSA Gate B: what is checked

**This is not an end-to-end refinement of the Rust key generator or signer.**
`MlDsaGateB.SignCorrect` and `MlDsaGateB.Witness` are the separate correctness and
existence results about the shared executable FIPS 204 specification. They do not
establish a connection from an arbitrary Rust key or signature to those algorithms.
The old parallel Lean implementation of keygen and signing and its pins are gone.

## Live extraction

Run these commands from the repository root after the pinned Aeneas setup used by
the ML-DSA proof workflow:

```sh
bash ml-dsa/proofs/extract-gate-b/extract.sh --check
(cd ml-dsa/proofs/lean-gate-b && lake build)
python3 -I -B ml-dsa/proofs/scripts/verify_statements.py \
  --project ml-dsa/proofs/lean-gate-b \
  --spec ml-dsa/proofs/lean-gate-b/statements.json \
  --require-cone-hashes
python3 -I -B proofs/check_spec_link.py
```

The first command regenerates the selected declarations into a temporary directory
and compares them with `MlDsaExtractGateB/{Types,Funs,Hints,Entry}.lean`. Omit `--check`
to regenerate the files in place. The unified `ml-dsa-gate-b` suite runs the drift
check before building Lean. The check covers these declarations, **not** arbitrary
changes elsewhere in `ml-dsa/src` or the bodies of filtered dependencies.

| Rust subject | Lean result | Boundary |
| --- | --- | --- |
| `sampling::coeff_from_half_byte` (`sampling.rs:21`) | `RefinesFips.coeff_from_half_byte` vs. `Spec.Fips204.coeffFromHalfByte` | All nibbles, both eta values. Success is required. The rejection flag is checked; a rejected coefficient is unspecified. This private function is called by the scalar tail of `rej_bounded_coeffs`. |
| `Hint::bit_pack` (`hint.rs:334`) | `HintPack.pack44`, `pack65`, `pack87` vs. `Spec.Fips204.hintBitPack` | Every matrix whose weight is at most omega. The proof covers both nested loops, true positions, padding and cumulative row cuts. It does not cover full signature encoding. |
| `proof_harness::elem_{power2round,infinity_norm,decompose_*,high_bits_*,low_bits_*}` (`lib.rs:286–324`) | `RefinesFips` and `SpecLink.coefficient_norm_check` vs. `Spec.Rounding` and `Spec.Fips204` | All canonical coefficients (`x < Spec.Ntt.q`), both gamma2 values. These are extracted scalar/reference implementations, not the optimized array paths. Signed low parts are compared in their residue representation. |
| `module_lattice::Elem<BaseField>::sub` and the 8192 specialization of `algebra::div_rem` | `RefinesFips.field_sub`, `div8192` | Arithmetic helpers, not a transform or vector theorem. The other two reciprocal divisions are proved inside the decomposition proofs. |

The production sampler and hint packers are distinct from the scalar reference
entry points. In particular, the algebraic carry condition in `RoundingLemmas`
is a mathematical lemma about `MakeHint`, not an extraction of `Hint::from_low_bits`.

## Translation and primitive boundary

The harness is a separate no-std crate with the path dependency `../..`, defaults
off and `proof-harness` on. Its lockfile pins both patched dependencies. The script
uses the repository's Charon and patched Aeneas, on x86-64, with
`--cfg keccak_backend="soft" --cfg ml_dsa_backend="scalar"`. Signing and sampling
use the production Rust source paths. No extraction-only Rust configuration is
enabled.
This trusts the Rust compiler/MIR, Charon, Aeneas and its Lean library, and the
following selection and binding steps. No ML-DSA operation is supplied in Lean
as a substitute for missing Rust code.

- Charon's explicit private start point is not a local function and has no harness
  caller. Aeneas would drop it in its unused-function pass. The script checks the
  exact singleton foreign root and sets only that item's `is_local` metadata bit.
  No body, type or call is edited.
- The scalar pass retains the complete generated types and functions.
  Aeneas emits four occurrences of an i32 literal 1 as the argument to the
  u32-only `Std.U32.wrapping_shr` primitive. `select.py` checks the count and
  supplies the same signed-to-unsigned cast as in the preceding shift check.
  It also normalizes checkout and Cargo paths in source comments.
- The second pass instantiates `Signature::encode` at 44, 65 and 87. The
  selector copies complete declaration blocks for the three hint packers,
  their loops and dependencies (six type blocks and 25 function/constant
  blocks), retaining their source locations. No function bodies are spliced
  or synthesized. Full `encode_z` and signature concatenation are not part of
  this slice; their iterator and CPU-dispatch dependencies are not imported.
- Explicit Charon opacity filters: `ctutils`, `sponge_cursor`,
  `ml_dsa::ntt::kernel::{avx2_cpuid,avx512_cpuid,avx2,avx512}`,
  `ml_dsa::ntt::avx512_ntt`, `ml_dsa::sampling::{avx2_cpuid,parallel}`,
  `ml_dsa::sampling::rejection::avx2`, and
  `keccak::backends::soft::{keccak_p_inline,Backend::get_par_f1600_lanes}`.
  These filters apply only to the existing checked slices, not the release probes. Before patch 0037, an attempt
  to translate the unrolled permutation was stopped above 6 GiB resident
  memory. The patch reduces translation costs, but the permutation is still
  outside this proof. Standard-library operations and
  monomorphized array, iterator, integer and choice operations use the patched Aeneas library.

`FunsExternal.lean` implements the following eight generated template slots
with transparent primitive bindings. The script checks the declaration
inventory, not the correctness of the primitive semantics. The closed kernel modules
need no declarations from an external types template.

| Slot | Interpretation |
| --- | --- |
| `I64.Insts.CoreConvertFromU32.from` | Aeneas unsigned-to-signed widening cast |
| `core.num.U32.trailing_zeros` | Lean `BitVec.ctz` |
| `core.num.U32.ilog2` | `Nat.log2`, panic on zero |
| `core.panicking.panic_const.panic_const_shr_overflow` | Aeneas panic result |
| `ctutils.choice.Choice.select_u32` | Aeneas `Mono.u32_ct_select` |
| `ctutils.choice.Choice.to_u8` | Aeneas Boolean-to-byte conversion |
| `U32.Insts.CtutilsTraitsCt_eqCtEqU32.ct_eq` | Aeneas `MonoCtEq` on U32 |
| `U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt` | Aeneas `Mono.u32_ct_lt` with swapped arguments |

## Production entry points and open obligations

The third pass monomorphizes the same public Rust `SigningKey::from_seed`,
`ExpandedSigningKey::sign_internal` and `ExpandedSigningKey::sign_deterministic`
methods for ML-DSA-44, 65 and 87. The calls select the normal parallel sampling
backend. The destination adapters in `sampling/parallel.rs` build the lane
iterators inside that backend. The normal mask pool is retained, including
refill and lookahead; it borrows the unchanged seed at each call instead of
storing a cross-iteration reference. The single-instance tests check sampler
ordering; the pool test compares every legal ML-DSA-44 batch to direct sampling
for one fixed input. Neither these tests nor the Lean theorems establish timing
or backend equivalence.

The entire translation, including both unfilled templates, is fingerprinted in
`Entry.lean` after source-path normalization. The complete Rust source of
`sampling/parallel.rs` is also hashed so that a change inside a filtered
lane adapter cannot pass unnoticed. This does not verify its behavior.
`entry.py` keeps whole declaration blocks for the entry points, rejection loop
and selected dependencies. It extracts **types** of unlinked callees from
the generated declarations and templates and exposes them as universally
quantified `Callees` fields. There is
no instance assigning these fields and no assumption in that interface about
their behavior. A separate namespace avoids mixing the monomorphization indices
from the three runs. Both the scalar and entry translations generate the
same `Eta` type, including a root discriminant instance. The selector checks
that these declaration blocks match and qualifies references to use the scalar
declaration once, avoiding two root instances with the same name.
The two-argument `Iterator.step_by.default` is used in place of its trait wrapper at three checked sites; the latter ignores the
dictionary argument omitted by Charon (see `step_by_specialization`).
The normal Aeneas name-printer fallback for missing monomorphized trait
metadata is enabled. A translation error,
partial output, unexpected call count or changed fingerprint fails the check.

This open compilation is necessary because generating Lean source is not the
same as type-checking the full translation. For example, under the pinned
toolchain, the zip-next template for a pair of mutable iterators returns
`Option Unit`, but callers in the Montgomery loops destructure that value as a
pair. The monomorphized array-from-closure paths also request unavailable
`MonoFromFn` instances. Removing patch 0035 restores the interpreter's
loan-projector check. No missing body was implemented by a parallel Lean
implementation.

### Open interface

The generated `Callees` record in `Entry.lean` is the exact inventory, including
the original names and all monomorphic signatures. Its 73 fields are grouped
below. The separate `Cursor` parameter is the SHAKE cursor type.

| Fields | Operations not linked in the open module |
| --- | --- |
| 0–4 | Slice conversion, slice iterator and stepped nonce iterator construction and advancement |
| 5–7 | `encode_w1` |
| 8–13 | Matrix construction and inverse-transformed matrix products |
| 14–29 | Vector addition, decomposition, norm comparisons and subtraction |
| 30–35 | `Hint::from_low_bits` and `hamming_weight` |
| 36–40 | Inverse-transformed polynomial products |
| 41–45 | Vector NTT (`ntt::ntt_vector`) |
| 46–59 | Parallel filling of masks, matrices, secret-vector pairs and mask-pool refills |
| 60–62 | Public-key encoding |
| 63–67 | Polynomial clone and NTT, vector Power2Round |
| 68–72 | SHAKE clone, initialization, finalization, absorption and reading |

### Entry-point theorems

- For each parameter set, `seed*` proves that a successful key generator stores
  the input seed. `context*` proves that the public deterministic signer rejects
  contexts longer than 255 bytes exactly as the Spec does. These results hold
  for **all** implementations of the open interface. `nonces*` checks the
  initial inclusive bounds and strides, not the implementation of iterator
  advancement.
- The three `weight*` theorems require no lower-level laws. A successful
  deterministic signing call must have checked the weight of the hint it
  returned and obtained a number at most omega. This follows by induction on
  the partial fixed point, not by assuming a bound on the loop. To turn that
  reported number into the mathematical weight requires an additional law.
  The three `signer_hint*` corollaries need exactly this law on the returned
  hint to obtain the Spec byte encoding from the extracted hint packer.
- `keygen44_of_components` proves composition of the generated key generator
  for successful returns. It assumes `XofLaws` and `Keygen44Laws`: SHAKE,
  matrix and vector generation, NTT product, addition, vector rounding and
  public-key encoding. Sampler inputs have the actual 32- and 64-byte
  widths. The product takes a sampled matrix and the transform of a
  canonical vector. The proof derives coefficients below q from sampling
  and inverse NTT, uses those bounds for addition and proves the sum
  canonical before Power2Round. Only ten-bit high parts reach the encoder.
  It checks the hash of the public key and projects the
  typed secret key with the Spec encoder, not the Rust byte encoder.
- `internal_digest` and `framed_digest` cover the generated message-builder
  loops, including the zero domain byte, context length, empty context and
  arbitrary multipart input to the internal method. The SHAKE and
  slice-iterator laws in `MessageComponents` remain open.
- `step44_of_components` links the four short-circuit checks to the two Spec
  guards and proves the accepted signature projection or the rejected next
  state. The `Attempt44Components` obligations cover the nonce iterator,
  mask pool and its invariant, NTT and vector kernels, SHAKE and challenge
  sampling, encoding, norm predicates and hint operations. Witnesses for
  successful subcalls are required even for computations skipped on an early
  return. No implementation of these contracts is provided.
- `loop44_of_attempts` proves by induction that a successful bounded Spec loop
  gives the same typed-signature projection from the generated rejection loop
  under the resulting one-attempt law. The budget must stay within the 16-bit
  nonce space. This is not a termination proof.
- `internal44_of_components` and `deterministic44_of_components` compose these
  results for the generated public methods. They compare successful returns
  on both sides, with `fuel * l ≤ 65536`, using the Spec encoder for the typed
  Rust signature. In addition to the obligations above, the theorems require
  the key decoding and matrix relations in `Sign44Laws` and the SHAKE
  contracts in `XofLaws`. They do not establish that a call succeeds or
  verify the Rust signature byte encoder.

## Full release probes

The checked hints and entry slices translate without patch 0035. The Rust
vector transform writes directly into the corresponding output polynomial;
packing uses the module-lattice encoding widths, with indexed writes at
byte-aligned group boundaries. The inverse row dispatcher matches the
optional product before passing the two cases to the kernels. These changes
do not supply a proof for any of the 73 open operations.

Use `extract.sh --probe keygen`, `--probe sign`, `--probe internal`, or
`--probe top` to translate all three parameter sets for the indicated
entry points with the release profile and automatic backend selection.
These probes use `../extract-gate-a/release.sh`, with no Charon opacity
filters, Rust configuration overrides, or LLBC edits. They do not write
the checked files.

For key generation (and for all nine roots together), the first error
is in `fill_matrix`, which constructs an iterator over borrowed destinations:

```text
[Error] Internal error, please file an issue
Source: '<repo>/ml-dsa/src/sampling/parallel.rs', lines 1137:0-1140:1
Compiler source: interp/InterpBorrowsCore.ml, line 1492
```

The deterministic signers stop in the parallel sampler. The internal
signers stop at a function-pointer call in the sponge cursor:

```text
[Error] Internal error, please file an issue
Source: '<repo>/ml-dsa/src/sampling/parallel.rs', lines 42:0-42:91
Compiler source: interp/InterpBorrowsCore.ml, line 1492

[Error] Function pointers are not supported yet
Source: '<cargo-registry>/sponge-cursor-0.1.0/src/lib.rs', lines 119:12-119:25
Compiler source: interp/InterpStatements.ml, line 1324
```

Each probe selects 44, 65 and 87 together; the first error is not
necessarily the first error for each parameter set in isolation.
