# What the Gate A and B theorems establish

Scope: the four statement inventories at `97a91fa6` (45 + 33 + 77 + 38
pins), plus their unpinned composition lemmas. The tables separate missing
implementation proofs from valid results about the specification. A successful
kernel axiom audit does not discharge a theorem's explicit premises. There is
no full, closed Rust-to-FIPS verifier or signer among these pins.

The release decoder change preserves all 33 original SLH Gate A statements.
It adds the SHAKE-128s `Wire.Shake.sig_lanes_refine_fips205` result and five
support pins for wrapping arithmetic and the two 16-byte copy loops. Only
the eight original Rust decoder definition cones changed. This connects the
actual decoded arrays to FIPS block indices, not the hash computations that
consume them.

## ML-DSA verification

[Statements](../ml-dsa/proofs/lean-gate-a/statements.json) ·
[Dispatch](../ml-dsa/proofs/lean-gate-a/MlDsaGateA/DispatchAgrees.lean) ·
[Spec link](../ml-dsa/proofs/lean-gate-a/MlDsaGateA/SpecLink.lean) ·
[Translation boundary](../ml-dsa/proofs/lean-gate-a/TRUSTED.md)

| Theorems (under `MlDsaGateA`) | What remains open |
| --- | --- |
| `DispatchAgrees.dispatchVerify_eq_fips`, `DispatchAgrees.verify_agrees`, `SpecLink.verify_agrees_spec_fips204` | `BackendSuite.Refines` is the conjunction of the three pointwise verifier equalities. Case analysis selects one; the two-profile result uses transitivity. The first two quantify over an arbitrary reference function. Only the last specializes it to `Spec.Fips204.verify`; none instantiates any Rust verifier. |
| `DispatchAgrees.dispatch_batch_agrees`, `SpecLink.dispatch_batch_agrees_spec_fips204` | The first assumes the three equalities to the modeled single verifier. The second assumes all three FIPS equalities **and** `hSingleSpec` for the modeled single verifier. |
| `DispatchAgrees.dispatch_no_ud_with_override`, `dispatch_no_ud`, `dispatch_rejection_no_ud`, `profiles_valid_and_reachable`, `os_disabled_avx512_would_ud` | Validity, dispatch and instruction sets are definitions over CPU profiles. Neither a lifted dispatch routine nor an instruction trace occurs here. |
| `BatchEqSingle.parSponge_lane_eq`, `BatchPrimitives.buildDedup_active_sound`, `verifyChunk_eq_map`, `verifyEncodedBatch_eq_map`, `verifyEncodedBatch_length`, `batch_eq_single`, `batch_dedup_nonvacuity_witness` | All of `BatchEqSingle.lean`, including `verifyChunkPar_eq_map`, reasons about a schedule, deduplication and abstract primitive functions. The witness uses toy primitives. |
| `DecodeStrict.key44_refines`, `key65_refines`, `key87_refines`; `key44_returns`, `key65_returns`, `key87_returns` | Field agreement on normal return is not total construction. The latter three prove the split and t1 unconditionally, then require specific successful expansion and cache calls for constructor success. |

The `mlDsa{44,65,87}_{valid,sizes}`, `SpecLink.constants_and_params_match_spec`
and `rounding_useHint_matches_spec` pins are parameter and arithmetic facts.
The `DecodeStrict` hint and signature `_refines` / `_strict` pins and
`t1_{44,65,87}` are genuine decoder results, not verifier proofs. In particular
universal quantification over `Calls` is *not* an assumption of functional
correctness. The `ZAgreement` premises of `sig{44,65,87}_from_z` are discharged
by `z{44,65,87}_agrees`.

## SLH-DSA verification

[Statements](../slh-dsa/proofs/lean-gate-a/statements.json) ·
[Dispatch](../slh-dsa/proofs/lean-gate-a/SlhDsaGateA/VerifyAgrees.lean) ·
[Spec link](../slh-dsa/proofs/lean-gate-a/SlhDsaGateA/SpecLink.lean) ·
[Translation boundary](../slh-dsa/proofs/lean-gate-a/TRUSTED.md)

| Theorems (under `SlhDsaGateA`) | What remains open |
| --- | --- |
| `verify_agrees_spec_fips205`, `verify_batch_agrees_spec_fips205` | `hScalarSpec` is the entire scalar verification equality to `Spec.Fips205.verify` for every item. `impls.Sound` additionally requires hash agreement. There is no `verify_refines_fips205` theorem at this revision. |
| `BackendSuite.Sound.oracle_eq`, `verify_agrees_all_backends`, `verify_agrees`, `verify_batch_agrees` | `Sound` assumes equality to the scalar oracle for f1600, Hmsg and SHA2 F/H/T. `canonicalBackendSuite_sound` assigns the same oracle to every configuration; it is not a witness for multiple Rust backends. |
| `dispatch_no_ud_with_override`, `dispatch_no_ud`, `dispatch_covers_all_backends`, `os_disabled_xcr0_would_ud` | As with the selection and instruction lemmas in `VerifyAgrees.lean`, these are CPU-model properties. |
| `Adrs.wotsHash_word3_add_delta`, `parFirstBlockIter_wots_lane`, `lockstepT_eq`, `verifyBatchBytes_eq_map`, `batch_eq_single`, `verify_batch_all_iff`, `batch_eq_single_nonvacuous`, `wotsSlots_exact` | All of `KeccakModel.lean`, `BatchViews.lean` and `BatchEqSingle.lean` uses mathematical addresses, slots, hash functions or schedules. This includes the intermediate FORS, WOTS+, XMSS and hypertree equivalences. `wotsSlots_exact` starts from the Spec decoder, not Rust. |

`allParamIds_length`, `mem_allParamIds`, `all_params_valid`, `pkBytes_exact`,
`sigBytes_exact`, `component_sizes_exact`, `params_match_spec_fips205` and
`batch_params_eq_spec` are parameter facts. `Wire.{Shake,Sha2}.{key,sig}_{refines,strict}`
are extracted 128s decoder results; they do not invoke a verifier.

## ML-DSA signing and key generation

[Statements](../ml-dsa/proofs/lean-gate-b/statements.json) ·
[Entry points](../ml-dsa/proofs/lean-gate-b/MlDsaGateB/EntryPoints.lean) ·
[Translation boundary and full callee inventory](../ml-dsa/proofs/lean-gate-b/TRUSTED.md)

| Theorems (under `MlDsaGateB.EntryPoints`) | What remains open |
| --- | --- |
| `keygen44_of_components` | Successful Rust return, `XofLaws` and `Keygen44Laws`: SHAKE, matrix and secret sampling, transformed product, addition, rounding and public-key encoding. The secret-key byte view uses the Spec encoder. |
| `step44_of_components`, `loop44_of_attempts` | The step derives `Attempt44Law` from `Attempt44Components` at each reachable state: iterator, mask pool, products, decomposition, W1, challenge, sampling, norms, hint and weight. The loop consumes that law, an invariant, the nonce bound and a successful bounded Spec loop. |
| `internal_digest`, `framed_digest` | `MessageComponents` supplies SHAKE and iterator laws; the builder must return. |
| `raw44_agrees` (private), `internal44_of_components`, `deterministic44_of_components` | `XofLaws`, `Sign44Laws` (key decoding, matrix, message components and invariant with attempt components), nonce budget and successful results on **both** sides. Equality of the projected signature to the Spec bytes is derived, not literally a premise. No corresponding 65 or 87 composition theorem exists. |
| `signer_hint44`, `signer_hint65`, `signer_hint87` | On successful signing, `hw` must identify the open call's reported count with the mathematical weight of the returned hint. |

`seed{44,65,87}` and `weight{44,65,87}` are partial properties of successful
calls, not assumptions that the resulting seed or count is correct.
`context{44,65,87}` handles only overlong contexts; `nonces{44,65,87}` only
constructs the iterator. The 73 fields of `Callees` and the cursor are not
instantiated by shipping callees.

The following are specification or arithmetic results, **not** extraction
proofs. This classification applies also to the supporting lemmas in those
files:

- `SignCorrect.sign_correct`, `sign_correct_mlDsa44`, `sign_correct_mlDsa65`,
  `sign_correct_mlDsa87`, `sign_verify_correct`, `sign_deterministic_correct`,
  `wApprox_eq`, `cs_bound`. The keygen and signing premises are Spec successes,
  not a premise that verification succeeds.
- `Witness.good44/65/87`, `check44/65/87`, `nonvacuous_mlDsa44/65/87` and
  **all** `WitnessFast*.lean` results, including `keyGen_eq`, `signOk_eq` and
  `check_sound`. The list/number evaluator is related to the Spec; `signOk_eq`
  compares only success at fuel one. The actual examples use messages
  `[0]`, `[0]`, `[1]` respectively. These are real Spec witnesses, not
  witnesses of a production signer or of the component laws.
- `NttAlgebra.{ntt_add,ntt_sub,invNtt_add,invNtt_sub,ntt_invNtt,invNtt_ntt,invNtt_multiplyNTTs}`,
  `RoundingLemmas.{useHint_makeHint,highBits_add_small,lowBits_check,lowBits_eq,lowBitsCarry_eq_makeHint}`,
  `Codec.{decodePk_encodePk,decodeSk_encodeSk,decodeSig_encodeSig,hintBitUnpack_hintBitPack}`,
  `Sampling.{sampleInBall_inv,expandS_inv,accum_centered_bound}`, `PolyAlg`, and
  `SpecLink.{shipped_iff,constants_agree,centered_toModQ_are_spec,shipped_params,ntt_is_spec_ring_iso,rounding_laws_are_spec,encodings_have_spec_sizes,spec_sizes}`.

The scalar `RefinesFips`, `HintPack.pack{44,65,87}` and
`SpecLink.coefficient_norm_check` pins compare individual functions, not
the full signing path.

## SLH-DSA signing and key generation

[Statements](../slh-dsa/proofs/lean-gate-b/statements.json) ·
[Composition](../slh-dsa/proofs/lean-gate-b/SlhDsaGateB/RefinesFips.lean) ·
[Translation boundary and full callee inventory](../slh-dsa/proofs/lean-gate-b/TRUSTED.md)

| Theorems (under `SlhDsaGateB`) | What remains open |
| --- | --- |
| `keygen_refines_fips` | `XmssRootCorrect` requires the top XMSS node to return the specified root. `xmss_root_dispatch` proves only selection of its implementation. |
| `Sponge.shake256_update_spec`, `Sponge.shake256_finalize_xof_into_spec`, `update_msg_group_spec`, `update_msg_parts_spec`, `prf_msg_refines_fips`, `h_msg_refines_fips` | `Shake256Correct`: permutation, cursor absorption and first squeeze. The two callback lemmas `with_f1600_eq` and `with_f1600_1_eq` take particular call returns. |
| `fors_sk_gen_refines_fips`, `fors_node_refines_fips` | The first needs `prf_sk` correctness, the second `ForsHashCorrect` (PRF, F, H). The latter follows the one-lane branch. |
| `raw_sign_refines_fips`, `sign_refines_fips` | `SignComponents` requires `Shake256Correct` plus complete FORS signing, FORS recovery and hypertree signing contracts. Message framing and composition do not prove these subcalls. |
| `cached_sign_eq_plain_of_agreement`, `hypertree_agreement`, `cached_sign_eq_plain`, `cached_sign_refines_fips` | The first consumes successful precomputation and `HypertreeAgreement`. The second derives agreement from `CacheLayersValid`: WOTS signing, authentication path, reconstruction, lookup and final-root obligations at reachable layers. The last two need precomputation success and validity; the FIPS conclusion needs `SignComponents` too. |

`hypertree_agreement_zero` has no component premise; the precomputation
premise in `cached_sign_eq_plain_zero` is supplied by `precompute_zero`.
`precompute_binding` observes fields of a successful result, not validity.
Context, randomness, cache guard, digest split, address, initialization
and layout lemmas are narrower properties and do not imply successful signing.

All theorems in `Lemmas.lean` and `SignCorrect.lean` concern mathematics or
the specification: the pins are `wf_all`, `sign_correct`, `sign_det_correct`,
`sign_verify_correct`, `sign_correct_all12`, `wots_correct`, `xmss_correct`,
`fors_correct`, `ht_correct` and `climb_correct`. There is no SLH Gate B
`Witness*.lean` file.

## Reproduce the release extraction probes

Use Charon `9e193f0317dacc822cc864c1798b117c70dcf7df`, Rust
`nightly-2026-09-17`, and Aeneas `2e3d4488280bb8a95411db81019a7854a784861f`
with the crate's numbered patches **excluding ML patch 0035** (ML:
0001–0034, 0036–0037; SLH: 0001–0034). Set `CHARON`, `ML_AENEAS` and
`SLH_AENEAS` to those binaries. The usual ML setup applies 0035; do not
use its default translator for these probes.

The optional Gate A `verify` feature monomorphizes the production cold ML
verifier or typed SLH verification with context. It does not participate
in the default decoder extraction. The probes below use the locked
harness dependencies and a release build, not the historical snapshots.
They do not enable `cfg(aeneas)`, force software Keccak, hide component
bodies with Charon filters, edit LLBC, or select declarations out of
partial output. They are diagnostics, **not** additional passing gates.

Run from the repository root in Bash. Each call uses a separate output
directory. Inspect both exit status and diagnostics: partial Lean files
are not evidence of successful translation.

```bash
probe() (
  set -eu
  alg=$1 gate=$2 features=$3 backend=$4
  shift 4
  unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
  extra=() roots=() opts=()
  if [[ $alg == ml-dsa ]]; then
    aeneas=$ML_AENEAS
    extra=(--include module_lattice)
    if [[ $backend != auto ]]; then export RUSTFLAGS="--cfg ml_dsa_backend=\"$backend\""; fi
  else
    aeneas=$SLH_AENEAS
  fi
  for root in "$@"; do roots+=(--start-from "crate::$root"); done
  if (( $# == 0 )); then roots=(--start-from-pub); fi
  if [[ -n $features ]]; then opts=(--features "$features"); fi
  cd "$alg/proofs/extract-gate-$gate"
  out=$(mktemp -d)
  echo "$out"
  "$CHARON" cargo --sysroot default --monomorphize --no-dedup-serialized-ast "${roots[@]}" \
    --lift-associated-types '*' --treat-box-as-builtin \
    --reconstruct-fallible-operations --reconstruct-panic-calls \
    --reconstruct-asserts --reconstruct-matches --hide-marker-traits \
    --hide-allocator --remove-unused-self-clauses --remove-adt-clauses \
    --unbind-item-vars --deallocate-all-locals \
    --include "${alg/-/_}" --include signature --include shake --include digest \
    --include keccak --include sponge_cursor --include ctutils "${extra[@]}" \
    --dest-file "$out/release.llbc" -- --lib --locked --release "${opts[@]}"
  "$aeneas" -backend lean -core-arch -feature-gates -split-files -no-progress-bar \
    -print-error-emitters -abort-on-error -sequential -dest "$out/out" "$out/release.llbc"
)

# auto includes the AVX-512 path; avx2 still checks CPU support.
probe ml-dsa a verify scalar verify44 verify65 verify87
probe ml-dsa a verify avx2   verify44 verify65 verify87
probe ml-dsa a verify auto   verify44 verify65 verify87
probe ml-dsa a batch auto batch
probe slh-dsa a verify auto verify
probe slh-dsa a batch auto batch
probe slh-dsa a batch auto batch_with_context
probe ml-dsa b keygen,sign,internal auto keygen sign sign_internal \
  keygen65 sign65 sign_internal65 keygen87 sign87 sign_internal87
probe slh-dsa b '' auto
probe ml-dsa b sign auto sign sign65 sign87
probe slh-dsa b '' auto sign
```
