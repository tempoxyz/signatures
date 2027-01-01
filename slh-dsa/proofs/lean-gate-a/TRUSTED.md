# Gate A: SLH-DSA wire decoding

Run `../extract-gate-a/extract.sh --check` after the pinned Charon/Aeneas
setup, then `lake build`. The drift check uses Cargo's release profile.
Both hash families use production features
(`alloc`, no PKCS#8 wrapper). The default roots are public TryFrom
calls. FORS and hypertree decoding use one production path: each indexed
loop checks the result of the nested TryFrom before writing its element.
The emitted code also includes the XMSS, WOTS and FORS tree loops.

The LLBC goes directly from Charon to Aeneas. Rustc remaps the repository
prefix to `<repo>` before extraction; Charon uses `/cargo` for Cargo home.
The generated Lean files are compared byte-for-byte. No local collector,
iterator dictionary, closure adapter or formatting dictionary is supplied. Trust the compiler, translator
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

## SHAKE-128s release lane operations

The same check also runs Charon directly on the locked `slh-dsa` library,
starting at `hashes::shake::{load, template, store}`, `wots::chain` and
`fors::index` with `alloc` and the release profile. The last two are
checked index conversions, not hash loops. [Lanes/Funs.lean](SlhDsaGateA/Lanes/Funs.lean)
and its types are compared byte-for-byte with Aeneas output, without a
backend override. [FunsExternal.lean](SlhDsaGateA/Lanes/FunsExternal.lean)
aliases the monomorphic `u32::try_from(usize)` name to the pinned Aeneas
checked conversion. The blanket `TryInto` body is extracted. The
[statement and cone pins](SlhDsaGateA/Lanes/statements.json) are checked
separately from the decoder inventory by `extract.sh --check`.

- `load_refines_fips205` covers 16- and 32-byte inputs. Every loaded
  little-endian word is FIPS 205 `toInt` of the corresponding eight bytes
  in reverse order. Unused words in a four-word destination are unchanged.
- `template_refines_fips205` establishes the placement of the two SHAKE
  padding bytes for F and H. It proves that filling the address and message
  after padding gives the same state as padding after absorption.
- `template_chain_refines_fips205` reuses one extracted template for every
  step of the specification's Algorithm 5 fold.
- `template_store_refines_fips205` proves that the extracted writer returns
  the correct 16 digest bytes.
- `load_absorb_refines_fips205` proves word-wise XOR with the extracted
  loader equals byte-wise SHAKE absorption at any word position, including
  nonzero initial states and crossings of the 136-byte rate boundary.
- `keccak_lanes_refines_fips205` combines three loads (seed, address and
  message), the template and the writer to establish the F or H result.
- `store_t_refines_fips205` covers the final 16-byte write for T.
  `t_lane_refines_fips205` additionally connects every extracted load
  to T, for a seed, address and any list of 16-byte message chunks.

These results quantify over arbitrary seeds, addresses, messages of the
specified sizes and (for the writer) initial destination bytes. The
combined results use a word-wise XOR fold and the **Spec.Keccak** permutation.
They do not establish the Rust backend, lane scheduler, `f_many`, `h_many`,
`t_many`, `f_chains`, key generation, signing or verification.

## SHAKE-128s verification with the specification schedule

[Recovery.lean](SlhDsaGateA/Lanes/Recovery.lean) composes the extracted
decoder and lane equations. The statements are in the same lane pin set.

- `wots_chain_lane_refines_fips205` uses the extracted WOTS+ index and
  reuses one template through an arbitrary Algorithm 5 fold. Each step
  loads the address and node and writes back to that node.
- `wots_layer_refines_fips205` starts with a 7,856-byte signature and
  proves Algorithm 8 at any of the seven decoded layers. It feeds all
  35 chain outputs to T in order.
- `h_pair_lane_refines_fips205` proves H with independent loads of the
  left and right nodes, not a pre-concatenated input.
- `fors_lanes_refine_fips205` uses the extracted FORS index, all 14
  decoded secrets and all 168 siblings to recover the Algorithm 17 result.
- `verify_wire_lanes_refines_fips205` proves both existence and uniqueness:
  for arbitrary key and signature slices, message and context, the two
  release decoders return normally and the lane equations hold for an
  answer **if and only if** it equals `Spec.Fips205.verify`. This includes
  malformed lengths and contexts longer than 255 bytes.

The schedule, address encoding, message digest, digit and index
arithmetic, word folds, permutation and final comparison are mathematical.
There is no hypothesis that a verifier agrees with the specification.
The theorem is about those equations, not the extracted Rust verifier,
the parallel schedulers, or the separate `VerifyAgrees` dispatch model.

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

With the Phase 9 translator, both `verify` and `keygen` pass the indirect
calls and stop in the runtime Keccak dependency at revision `1804aac5`:

```text
[Error] Unimplemented: found a loan and its corresponding borrow in the same region abstraction
Source: keccak/src/backends/x86/times8.rs, lines 308:4-314:5
Compiler source: interp/InterpReduceCollapse.ml, line 781
```

For comparison, forcing the portable Keccak backend for the verifier
lets Aeneas emit Lean, but does not produce a checked module. For example,
the generated `advance_chains` passes `56#i32` to `U64.wrapping_shl`,
which expects a `U32`. The `Many::run` array constructors also require
`MonoFromFn` instances. No output of that diagnostic is installed here.

The F/H batch advances over active lane indices. The WOTS+ scheduler
fills empty lanes longest-first and runs the existing iterated first-block
backend until the shortest active chain finishes. The batch verifier and
single-signature kernels now share the permutation calls, so function
pointers do not remain live across the FORS index loop or lane refills.
`run_group` retains the compacted item indices, seed words and coordinates
in `GroupState`. FORS recovery, WOTS+ leaf generation and the XMSS climb
are separate functions; none is excluded from the probes.

These runs do not establish lane, backend, verifier or batch refinement.
The existing mathematical dispatch and batch theorems remain separate.
