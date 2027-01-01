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
Equal successful outputs imply equal inputs. For SHAKE-128s,
`Wire.Shake.decode_strict` combines the two production calls for arbitrary
input slices: each accepted value has the specified fields, and applying
`Spec.Fips205.encodePk` or `encodeSig` to those fields recovers the entire
input. A rejection by either decoder does not hide the other result.
This is not a theorem about the Rust byte writers, the other ten parameter
sets or verification.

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

From this directory, run each probe separately:

```sh
../extract-gate-a/extract.sh --probe verify
../extract-gate-a/extract.sh --probe batch
../extract-gate-a/extract.sh --probe batch_with_context
```

These are diagnostic runs, not part of the decoder drift check. They use the
locked SHAKE-128s harness, release MIR and runtime Keccak dispatch. They do
not exclude components. [check_roots.py](../extract-gate-a/check_roots.py)
reads the LLBC to check for structured production bodies under `slh-dsa/src`
before Aeneas runs. It does not modify the LLBC. Translation errors fail the
command; no probe output is installed in this suite.

The verifier reaches `f_many`, `h_many` and `f_chains`. The `keygen` probe
in [Gate B](../lean-gate-b/TRUSTED.md#release-extraction-without-component-exclusions)
also reaches `t_many`; single verification uses `t`, not `t_many`.
The FORS callback returns ordered child values instead of lending a sibling
to its caller. The SHAKE batch owns its address rather than capturing a
mutable reference. The public batch loops use explicit indices and a fresh
fixed-size group for empty contexts, passing only its active prefix.

The first error for `verify` is now in SHAKE message absorption:

```text
[Error] Function pointers are not supported yet
Source: '<cargo-registry>/sponge-cursor-0.1.0/src/lib.rs', lines 119:12-119:25
Compiler source: interp/InterpStatements.ml, line 1324
```

Both batch roots reach the FORS index loop in `run_group`, with the
permutation function pointers live across the loop:

```text
[Error] Not implemented yet
Source: '<repo>/slh-dsa/src/batch_verify.rs', lines 203:8-205:9
Compiler source: interp/InterpMatchCtxs.ml, line 359
```

Continuing diagnostics on the verifier LLBC without `-abort-on-error` also
reports the following in the shared F/H lane loop and the chain scheduler:

```text
[Error] Could not compute a loop fixed point in 2 iterations
Source: '<repo>/slh-dsa/src/hashes/shake.rs', lines 118:16-120:17
Compiler source: interp/InterpLoopsFixedPoint.ml, line 158

[Error] Could not compute a loop fixed point in 2 iterations
Source: '<repo>/slh-dsa/src/hashes/shake.rs', lines 191:24-193:25
Compiler source: interp/InterpLoopsFixedPoint.ml, line 158
```

In the Keccak dependency, the following failures are independent of the
FORS callback:

```text
[Error] Function pointers are not supported yet
Source: '<cargo-git>/keccak/src/backends.rs', lines 136:12-136:51
Compiler source: interp/InterpStatements.ml, line 1324

[Error] Could not match the contexts
Source: '<cargo-git>/keccak/src/backends/x86/times8.rs', lines 273:4-276:5
Compiler source: interp/InterpJoin.ml, line 1571
```

These runs do not establish lane, backend, verifier or batch refinement.
The existing mathematical dispatch and batch theorems remain separate.
