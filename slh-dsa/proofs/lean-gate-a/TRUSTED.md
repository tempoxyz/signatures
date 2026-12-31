# Gate A: SLH-DSA wire decoding

Run `../extract-gate-a/extract.sh --check` after the pinned Charon/Aeneas
setup, then `lake build`. The drift check uses Cargo's release profile.
Both hash families use production features
(`alloc`, no PKCS#8 wrapper). The default roots are public TryFrom
calls. FORS and hypertree decoding use one production path: each indexed
loop checks the result of the nested TryFrom before writing its element.
The emitted code also includes the XMSS, WOTS and FORS tree loops.

The LLBC goes directly from Charon to Aeneas. `normalize.py` normalizes only
source paths in comments. No local collector, iterator dictionary, closure
adapter or formatting dictionary is supplied. Trust the compiler, translator
and pinned Aeneas library semantics for slices, arrays, defaults and
arithmetic. The release MIR uses wrapping multiplication and addition
for dynamic slice offsets. `wrapping_mul_ok` and `wrapping_add_ok` use
the proved bounds to eliminate the modulus, not an assumption that Rust
performs overflow checks. Type-level sizes and the library range iterator
still use checked arithmetic.

`Wire.Shake` and `Wire.Sha2` quantify directly over the four generated
TryFrom functions. Every slice has an ordinary return, including wrong-length
errors. Both key fields and all three signature regions agree with FIPS 205.
Equal successful outputs imply equal inputs. These results do not cover the
other ten parameter sets or verification.

The separate mathematical batch model calls `Spec.Fips205.decodePk` and
`Spec.Fips205.decodeSig` directly. `BatchViews` schedules blocks of an already
decoded specification signature; it cannot accept or reject input.
`wotsSlots_exact` proves each WOTS lane is precisely its FIPS block for every
accepted input and all twelve parameter sets. In contrast,
`Wire.Shake.sig_lanes_refine_fips205` starts with a 7,856-byte slice
and proves that the release decoder returns all 14 FORS tree inputs
(secret plus 12 siblings) and all seven XMSS layers (35 WOTS+ inputs
plus nine siblings) at the corresponding `Spec.Fips205.block` offsets.
It does not use the batch model, an oracle or a verifier agreement
hypothesis. It stops at the input to the hash loops.

## Release verifier probes

The [diagnostic roots](../../../proofs/REFINEMENT_AUDIT.md#reproduce-the-release-extraction-probes)
use SHAKE-128s with no extraction configuration or component exclusions.
For `try_verify_with_context`, Aeneas stops at the `h_many` closure that
borrows a sibling from the signature. For `verify_batch_each`, it stops
at the nested loop that fills the per-chunk buffer. The first diagnostics
respectively (with the checkout prefix shortened) are:

```text
[Error] Can't end abstraction 69 as it is set as non-endable
Source: '<repo>/slh-dsa/src/fors.rs', lines 360:16-360:28
Compiler source: interp/InterpBorrows.ml, line 1213

[Error] Nested borrows are not supported yet
Source: '<repo>/slh-dsa/src/verifying_key.rs', lines 161:12-163:13
Compiler source: interp/InterpBorrows.ml, line 2023
```

The separate `verify_batch_each_with_context` probe avoids that buffer.
Translation still stops at the fallback loop's mutable zip before a complete
batch entry point is available:

```text
[Error] Internal error, please file an issue
Source: '<repo>/slh-dsa/src/verifying_key.rs', lines 184:12-186:13
Compiler source: interp/InterpReduceCollapse.ml, line 1151
```

Neither `impls.Sound` nor `hScalarSpec` in the dispatch theorems is
discharged by these probes or by the decoder proofs.
