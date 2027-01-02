# ML-DSA / SLH-DSA extraction and specification trust ledger

Source: signatures `1e0eecf48bff899a6f6a30de8a15abd6e15c902c` (R, historical source audit). The replay policy below comes from the separate `pq/freeze-phase-a-b` freeze manifest ([suites.json](suites.json)), not from R. This inventories the extraction and model boundaries, not a certification of Rust, the compilers or the standards. **`ml-dsa-extracted-snapshot` — pre-C12 snapshot (historical, NOT a claim about shipping code).** For this suite the freeze gate is replay-only: it audits committed Lean, builds `MlDsaExtracted`, and checks 95 statements, axiom sets and transitive definition hashes. No live regeneration is implied. Keep `ml-dsa/proofs/scripts/extract.sh --check` separate. In the current manifest, `ml-dsa-avx512` requires regeneration; `slh-dsa-extracted` replays committed Lean without regeneration.

## Pins and scope

| Item | Pin | Consumer | Why trusted | If wrong | Check and limits |
|---|---|---|---|---|---|
| Lean + Lake | v4.36.0; extracted project manifests, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 | Both extracted projects | Kernel and imported environments check terms with propext, Classical.choice, Quot.sound | Invalid proof or changed target | `proofs/gate.py` forbidden tokens + statement, cone and axiom verification; `test_verify_statements_negative.py` checks rejection, not compiler correctness |
| Rust → LLBC | Charon 9e193f0317dacc822cc864c1798b117c70dcf7df, nightly-2026-09-17 | General ML and SLH harnesses plus ML AVX-512 | Monomorphization, reachability from public roots, MIR lowering and panic reconstruction | Missing branch, assertion or state change | Compare LLBC roots, opacity and source spans; `--check` compares output, not semantics. Setup accepts existing executable files; cache presence does not authenticate binaries. |
| LLBC → Lean | Aeneas 2e3d4488280bb8a95411db81019a7854a784861f + R patch files 0001–0032 shared, ML adds 0033–0035 | Both `extract.sh` scripts | Borrow translation, error monad, target-feature assertions and builtin semantics | Wrong state, result or precondition | Regenerate with pinned source, inspect warnings, compare Types/Funs. 0033 adds AVX-512 mappings, 0034 adjusts Lean feature guards; neither is in SLH. |
| Build selection | R harness manifests; soft Keccak, `cfg(aeneas)`, ML also scalar NTT; Keccak 1804aac526cf12546dbce1fab662f0ca5a066fd8, ML module-lattice 59982ef2cedd0360e577bd4454e1d581e2c83bef | ML verify_internal and SLH SHAKE verification | cfg-selected implementations must agree with the intended backend | Alternative implementations escape the proof | Compare Rust ACVP across configurations. ML harness Cargo.lock at R names 809bf3eb instead; observed Cargo resolve the manifest rev, not a frozen snapshot dependency set. SLH cfg branches in hashes/shake.rs, hashes.rs and fors.rs bypass production paths. |
| ML AVX-512 extraction | `ml-dsa/proofs/extract-avx512` (freeze): `proof-harness`, `default-features = false`; Keccak `809bf3eb` (Cargo.lock:72); Charon `--preset=aeneas`; soft Keccak only, no `cfg(aeneas)`, no `--opaque` flags, no `FunsExternal` module | Selected ML AVX-512 kernels | Harness roots, intrinsic semantics and feature guards must match the intended kernels | A different path or guard can be proved | Compare Cargo.toml, Cargo.lock and extract.sh; `extract.sh --check` compares normalized Types and Funs, not runtime dispatch |
| ML postprocessing | R, scripts/extract.sh | ArrayI328.Insts.CoreCloneClone | Adds identity clone for Copy i32 lanes; normalizes imports and paths | Changed clone behavior or namespace | Inspect normalized diff and NTT tests; not a generated proof of Clone |
| SLH postprocessing | R, scripts/extract.sh | Shake name resolution, Result.unwrap | Qualifies Shake and inserts Unit Debug argument where regex matches | Wrong dispatch or panic representation | Inspect normalized diff; no literal Unit.Insts.CoreFmtDebug call in checked-in Funs |
| ML external types | R, MlDsaExtracted/TypesExternal.lean | SHAKE, AVX2 cache and array iteration | Nat cursor positions (136/168), byte UnsafeCell, lists for 8 vectors, 5 byte-array borrows or 256 u32 | Invalid cursor/state, unmodeled concurrency, iteration loss | H/A/M below; no atomic or layout proof |
| SLH external types | R, SlhDsaExtracted/TypesExternal.lean | SHAKE and ADRS | Nat cursor 136; lists for one/two slices; numeric BE U32/U64 wrappers and MonoFrom instances | Wrong position, byte order or order of inputs | H/D/S below; layout not proved |

## Patch 0035: ten hunks, nine files

P = `ml-dsa/proofs/aeneas-patches/0035-fix-interp-handle-AEndedProjLoans-matching-raw-ptr-s.patch`, SHA-256 `17b01a865eca6e9f478306513775677c1dc2dd2d8d864dabc3376e0da23ef3a6`. Numbering follows unified-diff order, not the commit message. The old line is the hunk start. All are OCaml changes. No individual revert result is claimed; the experiment below distinguishes direct branch evidence from inferred candidates. **0/10 hunks needed for the freeze manifest’s ML snapshot replay only** (no translator invoked); this says nothing about regenerating the snapshot or running the gate at R. **0/10 in the SLH patch set** (identical shared patches through 0032); **0/10 required for the separate AVX-512 suite** per the prior pre-0035 control recorded in ML SOUNDNESS. None of these facts proves the live ML harness translates. The Rust sites below are candidates or patch-author examples, not individual successful ablations.

| Item | Pin | Function / candidate | Assumption introduced | If wrong | Discriminating check |
|---|---|---|---|---|---|
| 1 InterpAbs:1460 | P | bind_outputs_from_output_input; IterMut::next | Bind child even if given-back type carries mutable borrows | Writeback can be dropped | Compare nested mutable iterator return + final arrays to Rust, including early exit |
| 2 InterpBorrowsCore:1489 | P | update_intersecting_aproj_loans; dot_minus_ntt_inverse | Unmatched projector is already consumed; warning suffices | Stale outstanding loan | Inspect warning against copied Option of shared refs; compare both minus cases |
| 3 InterpExpansion:587 | P | expand_symbolic_value_no_branching; symbolic raw pointer | Fresh region behaves as a valid borrow | Alias/lifetime constraints differ | Inspect raw argument LLBC, check alias and initialized-storage preconditions; no provenance proof |
| 4 InterpExpressions:1540 | P | eval_rvalue_not_global; addr_of_mut! in verifying.rs if translated | Raw address creation behaves as BMut/BShared | Reference validity can be assumed before initialization | Compare raw address construction and MaybeUninit write sequence with Rust; not covered by a scalar run alone |
| 5 InterpMatchCtxs:594 | P | MakeMatcher symbolic cases; bit_unpack loop | Empty ended loans keep right projection; AEmpty pairs return left | Distinct loop states can be identified | Check empty/no-marker guards and loop state after decode; M |
| 6 InterpMatchCtxs:1715 | P | match_aended_ignored_mut_borrow; bit_unpack | Left given_back_meta suffices when metadata disagree | Wrong branch value returned | Compare joined loop states and mutable results across both branches; M |
| 7 InterpPaths:188 | P | project_value; dereference of TRawPtr | Reinterpret as erased-region TRef | Invalid or aliasing access may be treated as valid | Check alignment, provenance, initialization and bounds at each dereference; no general differential proof |
| 8 InterpReduceCollapse:1147 | P | collapse_ctx_aux; iter_mut().zip() | All residual markers can be erased, not just shared ones | Lose side-specific loans or updates | Compare zipped writes, unequal lengths, loop exits; inspect remaining marker classes before erasure |
| 9 PureMicroPassesGeneral:2891 | P | intro_target_feature_asserts; non-Result target-feature body | Warning instead of saved error; body lacks inserted assertion | Unsupported instruction path may look total | Check every emitted feature guard and fail on warning; A only tests supported hardware |
| 10 SymbolicToPureExpressions:1225 | P | translate_end_abs_identity; copied shared-reference calls | Higher abstraction levels are inert if consumed and given-back sets are empty | Chained borrow effect lost | Inspect both remaining sanity checks and nested abstract calls; paired with hunk 2 |

### Experiment log

The local freeze-manifest snapshot replay (not regeneration at R) passed its 26-file forbidden-token audit. The local build was stopped during Lake (7133/7248 jobs), before the statement verifier ran. The 95 Audit.lean names equal both pin key sets, with all 95 hashes in SHA-256 hex form. This static inventory is not a successful kernel build or recomputation of the hashes.

Charon 0.1.322 (checkout at the pin above) emitted LLBC with has_errors=false for both actual harness invocations. The capture stopped at the translator boundary, not a successful drift check. The counts below come from non-null fun_decls, item_meta.opacity and path components (Impl rendered as _, generic instantiations dropped). ML: 338 transparent, 21 opaque, 359 foreign; SLH: 162 transparent, 6 opaque, 186 foreign. These are not counts of manually written models.

- **SLH**: no 0035 patch is specified. **0/10 required for the observed live SLH translation.** The wrapper timed out (exit 124), but its cached pre-0035 translator (`aeneas.792fc95b.bak`, after 0033, not a clean 0032 build) completed all 178 transparent translations. Running the unchanged normalization and diff portion of the script against its output returned 0. Both files were byte-identical: Types SHA-256 `f0d2dbd25dd9f6929bdb67fa24c5558d2320cfd70c9cc057d63c162afb531698`, Funs SHA-256 `20ee6d940e19095e193f6ac7ec59925199d3b2b8f49411e22c97c65251cf643e`. This is a file comparison, not a pass of the SLH Lean suite.
- **ML**: the same captured LLBC was passed to the cached pre-0035 `aeneas.792fc95b.bak` and the newer cached translator. The former reported internal errors in module-lattice/src/ntt.rs:96–98 (Vector Ntt), ml-dsa/src/hint.rs:190–192 (use_hint_encode_w1_inline), param.rs:329–331 (decode_t1) and verifying.rs:52–56 (PrecomputedValues::new), all reported through Interp.ml:686; the latter progressed past those points without those errors. This is evidence for the iterator group (hunks 1 and 8), not proof of individual necessity. The newer cache checkout also has 45bc7a92 (loop limit 32 instead of 2); it is **not** a clean single-variable control. Both ML controls were stopped during translation (310/328 pre-0035, 300/328 newer). No exact minimal patch set established.
- **Direct hunk evidence**: the newer ML run emitted `update_intersecting_aproj_loans: no matching AProjLoans` for sv_id 38 and 29, so hunk 2 demonstrably bypasses the prior sanity check. The pre-0035 binary failed on `ntt/kernel.rs:187–192` (dot_minus_ntt_inverse), `algebra.rs:392–394`, nested mutable zip in `encode.rs:34–39` (Unimplemented), and loops in `ntt/wide.rs:26–28,47–62`. The older binary also failed at `encode.rs:275–294` and reported “Could not match the contexts” at `hint.rs:378–380` in `Hint::bit_unpack`. These diagnostics do not by themselves distinguish the two matcher hunks or prove that dropping the level check in hunk 10 is necessary.
- Hunk 4: none of the seven literal RawPtr nodes in ML LLBC is an address-creation rvalue (four inherent-impl types and three local types in decode_t1_poly_avx512). SLH has none. Do not infer that 3/7 are required just because pointer types exist. The streaming cached helper with addr_of_mut! is opaque. The LLBC keeps hint::bit_unpack and kernel::dot_minus_ntt_inverse transparent; hunks 5, 6 and 10 are candidates, not verified requirements. Hunk 9 can suppress an error rather than repair a translation. For a necessity result, rebuild the pinned base with 0001–0034 and 0035 minus each hunk at the same iteration bound; require an error-free baseline, normalized Types/Funs equality and unchanged guards. No behavior-changing hunk is endorsed by a compile alone.

## Opacity inventory

Pins OML and OSLH are the respective `scripts/extract.sh` files at R, **not** the flag list that produced the archived ML Lean. An opaque path can match zero items; it grants no proof of an implementation. Rust paths below are relative to the corresponding crate. Counts refer to live LLBC function declarations, not theorem reachability. A matching alias or wildcard is not assumed effective from its spelling alone.

| Item: exact --opaque path | Pin | Consumer or source status | Why a boundary | If wrong | Check |
|---|---|---|---|---|---|
| `ctutils` (9 opaque) | OML, 0.4.9 | SigningKey ct_eq, algebra decompose/ct_max | Boolean Choice, compare and select via Mono/FunsExternal | Equality, masks or norm differ | M and extracted Proofs; no CT claim |
| `sponge_cursor` (4 opaque) | OML, 0.1.0 | SHAKE128/256 update and squeeze | Byte cursor in lieu of crate | Wrong stream across rates | H |
| `ml_dsa::ntt::kernel::avx2_cpuid` (1 opaque) | OML | kernel.rs has_avx2; scalar returns false | Runtime detection not modeled by scalar build | Wrong backend / unsupported instructions | A; check cfg and LLBC |
| `ml_dsa::ntt::kernel::avx512_cpuid` (1 opaque) | OML | kernel.rs has_avx512; scalar returns false | F/BW/DQ/VL probe omitted | Incorrect backend or feature assumption | V; positive hardware path needed |
| `ml_dsa::ntt::kernel::avx512` (2 opaque) | OML | NTT, inverse, row operations | Intrinsic and unsafe implementations excluded | Wrong transform or packed row | V; separate ml-dsa-avx512 covers selected functions only |
| `ml_dsa::ntt::kernel::avx2` (2 opaque) | OML | NTT, inverse, dot_minus | SIMD implementation excluded in current harness, unlike snapshot | Wrong NTT or dot product | A |
| `ml_dsa::sampling::avx2_cpuid` (0 opaque) | OML | Source probe is under sampling::rejection, not sampling | Stale path cannot establish probe exclusion | AVX2/POPCNT dispatch may remain even under scalar NTT | Inspect rejection.rs:24,62 and LLBC; Rj |
| `ml_dsa::sampling::rejection::avx2` (0 opaque) | OML | rej_ntt_coeffs, rej_bounded_coeffs_simd, rej_ntt_block_168 | requested opacity; zero observed matches; exclusion not established | Count/order or consumed length differs | Rj |
| `ml_dsa::sampling::parallel` (1 opaque) | OML | expand_a and parallel SHAKE lane processing | Multi-lane implementation outside serial reasoning | Matrix or domain order differs | sampling::tests::expansions_match_single_instances; V |
| `ml_dsa::ntt::avx512_ntt` (0 opaque) | OML | ntt.rs:15 re-export of kernel::avx512 | Alias, not an independent implementation | Mistaken belief path matches canonical name | Check LLBC canonical path; V |
| `ml_dsa::verifying::_::raw_verify_mu::verify_rows_cached_avx512` (0 opaque) | OML | No such helper in R; now verify_streaming_cached_avx512 | Historical selector | Stale exclusion gives false scope | Search verifying.rs; V |
| `ml_dsa::verifying::_::raw_verify_mu::verify_streaming_cached_avx512` (1 opaque) | OML | verifying.rs:134, cached raw_verify_mu | Raw pointers and streaming w1 are outside scalar interpretation | Wrong row, initialization or hash transcript | V; inspect LLBC opacity rather than assuming wildcard matches |
| `ml_dsa::verifying::_::verify_encoded_with_context::verify_rows_cold_avx512` (0 opaque) | OML | Now verify_streaming_cold_avx512 at verifying.rs:285; no cold wrapper root in harness | Stale selector; not proof of cold path | Cold and cached results can disagree | V |
| `keccak::backends::soft::Backend::get_par_f1600_lanes` (0 opaque) | OML | sampling/parallel.rs:119,288,468,884 | Permutation pointer selection external | Wrong permutation or lane count | H and expansions_match_single_instances; no pointer-specific proof |
| `ctutils` (2 opaque) | OSLH, 0.4.9 | SigningKey ct_eq; observed opaque ct_eq, and | Mono.slice_ct_eq and choice_and stand in for crate | Equality result differs | S plus extracted key equality; not timing |
| `sponge_cursor` (4 opaque) | OSLH, 0.1.0 | SHAKE256; observed opaque default, absorb_u64_le, pos, squeeze_read_u64_le | Cursor and byte operations modeled | Wrong XOF | H |

## Janus and VCVio

| Item | Pin | Consumer | Why trusted | If wrong | Check |
|---|---|---|---|---|---|
| Janus base J | Giulio2002/Janus 119fcccaf1e89c5599a0507948c2ff8a45bd4e47 | ML x86 suites, SLH scalar ELF | AMD64 decode, execution and traces represent the processor | ELF reasoning is about another machine | ML gate exact tracked diff and ancestry checked locally; SLH setup uses unpatched J and v4.34.1, not ML's patch-diff check. Scalar Sail tests do not validate EVEX. |
| InstrEVEX EOp additions | J + JP | shufps, shufpd | Preserve immediate and distinguish element widths | Wrong operation carried from decoder | Decode fixtures for PS; no PD occurrence in ML AVX-512 fixture found |
| DecodeEVEX.decodeOp | J + JP | map 0F, opcode C6 | pp=0/W0 PS, pp=1/W1 PD, vopI consumes imm8 and handles operands | Instruction length, mask or operands differ | DecodesNtt, DecodesInvNtt, DecodesUnred; no exhaustive illegal-encoding comparison |
| ExecEVEX.evalOp PS | J + JP | 512-bit NTT shuffles, imm 136/221 | Reuse AVX.pimmV, same four 2-bit selectors per 128-bit lane | NTT lane permutation differs | Blocks.lane32_shufps; silicon test below |
| ExecEVEX.evalOp PD | J + JP | PD semantics, not observed in above fixtures | Per lane j, SSE.pimmOp with imm divided by 4^j | Wrong doubleword-pair source | Silicon test below; no PD fixture proof claimed |
| Janus toolchain | J + JP | Lean build | v4.34.1 → v4.36.0 affects elaboration, not an ISA correction | Build or proof drift | ML x86 suites require pin, statement and cone checks |
| ML fork | tempoxyz/VCVio 836385b6452c73270942f435f0493415214b3cc7 | LatticeCrypto/MLDSA/Concrete/{Pure,VerifyBytes,Sampling}.lean → VerifyInternalSpec | pureShake uses Lean Keccak; decoding failure rejects; concrete parameters and FIPS transcription trusted | Proof establishes wrong byte-level target | Fork LatticeCryptoTest/MLDSA/PureVerify.lean tests ML-DSA-44 ACVP group 8 and malformed inputs, not the ML-DSA-65 bridge by itself; M. Snapshot assumes expandAWithin4096, sampleInBallWithin4096 and AVX2 ⇒ AVX. |
| SLH fork | same 836385b6 | HashSig/SLHDSA/External/Wire.lean → VerifySpec | approvedWireCodec and approvedPrimitives, internal vs pure domain/context construction | Wrong bytes or domain | HashSigTest/SLHDSA/External.lean round trips, tamper, truncation and overlong-context rejection; S |
| VCVio fork setup | both vcvio.rev at R | setup-vcvio.sh, downstream spec consumers | Trust locally checked-out files and pinned imports, not a branch name | Dirty checkout or altered spec changes target | Both rev files compared to local clean pinned checkout. ML checks HEAD, SLH fetches and checks out; neither alone checks a clean worktree. Relative to 6ee05fbd the fork adds 8c13c8c9, 0f22c60f and 28672bf0 via merge 836385b6. |

JP = `ml-dsa/proofs/scripts/janus-evex-v4.36.0.patch`, SHA-256 `a49362af3568b3921ae02f4962e21904e9b87299d98e1bef57bca532aea61be3`. Local `check_janus_pin` passed. The 512-case shuffle probe, Zen 4 benchmark and proof mutation are recorded local measurements, not scripts supplied by this checkout. The separate x86-64 shuffle probe executed all 256 imm8 values for each **unmasked register-register ZMM** form (512 disassembled instructions) on distinct low/high input tags. All lanes matched the selector formulas: PS source a for j%4 < 2 else b, index 4⌊j/4⌋ + ((imm >> (2(j%4))) & 3); PD source a on even j else b, index 2⌊j/2⌋ + ((imm >> j) & 1). This checks the formulas against hardware, not a direct run of Janus, masking, memory broadcast or exceptions.

## External model inventory

ML and SLH are the following pinned `lean-extracted/{MlDsaExtracted,SlhDsaExtracted}/FunsExternal.lean` files at R:

- ML SHA-256 `ea42908bf991a437d2fe3d2babcf9e89794eedabadde088e353b3533408d45e2`: 94 defs and 5 MonoFromFn instances.
- SLH SHA-256 `27d3b1a902ea8407e589a56857ff61faa5322e1bc42328058e94c8a27f76e715`: 38 defs.

F:n identifies an example use in the adjacent Funs.lean; E:n identifies a helper use in FunsExternal.lean. This is a textual call-site inventory, not proof of theorem reachability. No explicit call means no direct generated use identified; tests in those rows are related behavior only. Transparent definitions are checked by Lean, but correspondence with Rust remains trusted.

**Check key.** Unless explicitly marked as run, these are existing cross-checks or proposed discriminating tests, not fresh passing results. The Rust tests exercise their own source, not a direct model-vs-Rust equivalence harness.

- M: ML `tests/sig-ver.rs::acvp_sig_ver`, `tests/wycheproof.rs`; DecodeSpec, SigDecodeSpec, UseHintSpec and VerifyInternalSpec for snapshot behavior.
- N: ML `src/ntt.rs` ntt, ntt_inverse_of_products; NttPortableSpec.
- A: ML `src/ntt/avx2.rs` multiply_matches_the_portable_code and reduce_matches_the_portable_code; NttAvx2*Spec. CPU-dependent.
- V: ML `tests/avx512_differential.rs` differential_verify_mldsa44/65/87 on supported hardware.
- Rj: ML `src/sampling/rejection.rs` from_every_count, from_every_mask, short_inputs_and_output_tails.
- H: each ShakeSpec (default, absorb/update and squeeze/finalize against VCVio), plus M or S. No independent check of all chunk partitions.
- S: SLH `tests/acvp_ver.rs::test_verify_cvp`, `tests/known_answer_tests.rs::test_kat_shake_128s`, `tests/canonical_and_panic_free.rs`, VerifySpec.
- D: SLH `src/address.rs` field order and HashSuiteSpec, VCVio slhdsa_primitive_tests, S. AWS-LC ADRS fixtures are separate code, not proof of live layout.

### ML-DSA external declarations

| Item (line) | Pin | Example consumer | Trusted behavior | If wrong | Check |
|---|---|---|---|---|---|
| 22 `getLane32` | ML | E:39 | extract dword i at bit 32i | AVX2 lane order or reduction differs | A |
| 25 `getLane64` | ML | E:53 | extract qword i at bit 64i | AVX2 lane order or reduction differs | A |
| 28 `ofLanes32` | ML | E:38 | pack dwords with lane 0 low | AVX2 lane order or reduction differs | A |
| 31 `ofLanes64` | ML | E:52 | pack qwords with lane 0 low | AVX2 lane order or reduction differs | A |
| 34 `core.core_arch.x86.avx2._mm256_sub_epi32` | ML | F:6173 ml_dsa.ntt.avx2.reduce | wrapping dword subtract | AVX2 lane order or reduction differs | A |
| 48 `core.core_arch.x86.avx2._mm256_sub_epi64` | ML | F:1789 | wrapping qword subtract | AVX2 lane order or reduction differs | A |
| 58 `core.core_arch.x86.avx2._mm256_mul_epi32` | ML | F:1787 | signed dwords 0/2/4/6 → qword products | AVX2 lane order or reduction differs | A |
| 66 `core.core_arch.x86.avx2._mm256_srai_epi32` | ML | F:1908 ml_dsa.ntt.avx2.store_loop.body | sign masks by arithmetic shift 31 | AVX2 lane order or reduction differs | A |
| 80 `core.core_arch.x86.avx2._mm256_srai_epi32_1` | ML | F:6169 ml_dsa.ntt.avx2.reduce | arithmetic shift by 23 | AVX2 lane order or reduction differs | A |
| 95 `core.core_arch.x86.avx2._mm256_blend_epi32` | ML | F:1817 ml_dsa.ntt.avx2.montgomery_reduce | 0xaa blend: odd dwords from b | AVX2 lane order or reduction differs | A |
| 105 `core.core_arch.x86.avx2._mm256_unpacklo_epi32` | ML | F:6244 ml_dsa.ntt.avx2.split_lanes | low dword interleave per half | AVX2 lane order or reduction differs | A |
| 115 `core.core_arch.x86.avx2._mm256_unpackhi_epi32` | ML | F:6245 ml_dsa.ntt.avx2.split_lanes | high dword interleave per half | AVX2 lane order or reduction differs | A |
| 125 `core.core_arch.x86.avx2._mm256_unpacklo_epi64` | ML | F:6230 ml_dsa.ntt.avx2.swap_pairs | low qword interleave per half | AVX2 lane order or reduction differs | A |
| 133 `core.core_arch.x86.avx2._mm256_unpackhi_epi64` | ML | F:6231 ml_dsa.ntt.avx2.swap_pairs | high qword interleave per half | AVX2 lane order or reduction differs | A |
| 142 `core.core_arch.x86.avx2._mm256_permute2x128_si256` | ML | F:6216 ml_dsa.ntt.avx2.swap_halves | 0x20 selects both low halves | AVX2 lane order or reduction differs | A |
| 151 `core.core_arch.x86.avx2._mm256_permute2x128_si256_1` | ML | F:6217 ml_dsa.ntt.avx2.swap_halves | 0x31 selects both high halves | AVX2 lane order or reduction differs | A |
| 160 `ml_dsa.ntt.avx2_cpuid.init_get` | ML | No explicit call found | abstract AVX2 feature bit; no OS/cache model | unavailable backend selected or omitted | A; no CPUID parity check |
| 163 `ml_dsa.ntt.avx2_cpuid.get` | ML | F:2104 ml_dsa.ntt.dot_minus | abstract AVX2 feature bit; no OS/cache model | unavailable backend selected or omitted | A; no CPUID parity check |
| 170 `natTrailingZerosAux` | ML | E:186,189 | low-zero count with width fuel; zero returns width | wrong quotient or twiddle index | N |
| 174 `I64.Insts.CoreConvertFromU32.from` | ML | F:1300 module_lattice.montgomery.mul_i32_halves | unsigned 32 → signed 64, zero extend | wrong Montgomery intermediates | N |
| 177 `I32.Insts.CoreOpsArithAddI32.add` | ML | F:7274 module_lattice.montgomery.ntt_layer_loop0_loop0.body | checked i32 operation via Aeneas | overflow or wrong butterfly | N |
| 178 `I32.Insts.CoreOpsArithSubI32.sub` | ML | F:7273 module_lattice.montgomery.ntt_layer_loop0_loop0.body | checked i32 operation via Aeneas | overflow or wrong butterfly | N |
| 179 `I32.Insts.CoreOpsBitBitAndI32.bitand` | ML | No explicit call found | i32 bitwise mask | wrong signed mask | N |
| 181 `U64.Insts.CoreOpsBitNot.not` | ML | F:350 keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0.body | fixed-width 64-bit bitwise operation | Keccak state differs | H |
| 182 `U64.Insts.CoreOpsBitBitAndU64.bitand` | ML | F:355 keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0.body | fixed-width 64-bit bitwise operation | Keccak state differs | H |
| 183 `U64.Insts.CoreOpsBitBitXorU64.bitxor` | ML | F:231 keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0.body | fixed-width 64-bit bitwise operation | Keccak state differs | H |
| 185 `core.num.U32.trailing_zeros` | ML | F:2189 ml_dsa.algebra.div_rem | low-zero count with width fuel; zero returns width | wrong quotient or twiddle index | N |
| 188 `core.num.Usize.trailing_zeros` | ML | F:7178 module_lattice.montgomery.ZetasI32256.new | low-zero count with width fuel; zero returns width | wrong quotient or twiddle index | N |
| 191 `core.num.U32.ilog2` | ML | F:2173 ml_dsa.algebra.div_rem.SHIFT | floor log₂; panic at zero | divisor scale or panic differs | M |
| 194 `core.num.U32.wrapping_neg` | ML | F:4287 | wrapping 0 − x modulo 2³² | packed coefficient differs | M |
| 197 `core.num.U8.reverse_bits` | ML | F:5918 ml_dsa.ntt.avx2.ZETAS_loop.body | reverse 8 bits arithmetically | wrong twiddle table | A |
| 204 `core.panicking.panic_const.panic_const_shr_overflow` | ML | No explicit call found | unconditional shift panic | missing failure | M; no direct check |
| 207 `ctutils.choice.Choice.select_u32` | ML | F:2218 ml_dsa.algebra.div_rem | Choice true picks b; Boolean ↔ 0/1; unsigned equality/order | wrong decomposition or norm | M; no timing evidence |
| 211 `ctutils.choice.Choice.to_u8` | ML | F:2212 ml_dsa.algebra.div_rem | Choice true picks b; Boolean ↔ 0/1; unsigned equality/order | wrong decomposition or norm | M; no timing evidence |
| 214 `U32.Insts.CtutilsTraitsCt_eqCtEqU32.ct_eq` | ML | F:2967 module_lattice.algebra.Elem.Insts.Ml_dsaAlgebraDecompose.decompose | Choice true picks b; Boolean ↔ 0/1; unsigned equality/order | wrong decomposition or norm | M; no timing evidence |
| 218 `U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt` | ML | F:2877 ml_dsa.algebra.ct_max | Choice true picks b; Boolean ↔ 0/1; unsigned equality/order | wrong decomposition or norm | M; no timing evidence |
| 222 `core.hint.black_box` | ML | F:2865 ml_dsa.algebra.infinity_norm_chunk | black_box preserves value and mutable writeback | lost mask or update; no optimizer claim | M |
| 223 `core.hint.black_box_1` | ML | F:2832 ml_dsa.algebra.infinity_norm_chunk_loop2.body | black_box preserves value and mutable writeback | lost mask or update; no optimizer claim | M |
| 224 `core.hint.black_box_2` | ML | F:1202 module_lattice.montgomery.canonicalize | black_box preserves value and mutable writeback | lost mask or update; no optimizer claim | M |
| 225 `core.hint.black_box_3` | ML | F:2515 ml_dsa.algebra.high_bits_array_inline | black_box preserves value and mutable writeback | lost mask or update; no optimizer claim | M |
| 227 `SliceU8.Insts.CoreConvertAsMutSliceU8.as_mut` | ML | F:3476 ml_dsa.crypto.ShakeStateShake136.squeeze | identity mutable slice and writeback | squeeze output lost | H |
| 231 `signature.error.Error.new` | ML | Separate generated def F:5713 | unit error; generated namespace also defines Error.new at F:5713 | wrong rejection or diagnostics | M; not evidence of use |
| 237 `Array__m256i8.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | F:6506 ml_dsa.ntt.avx2.ntt_loop0.body | array/list or slice with zero cursor, preserve order | skip or reorder input | M |
| 241 `ArraySharedArrayU86405.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | No explicit call found | array/list or slice with zero cursor, preserve order | skip or reorder input | M |
| 245 `SharedArrayU6424.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | F:477 keccak.backends.soft.keccak_p_inline | array/list or slice with zero cursor, preserve order | skip or reorder input | M |
| 249 `SharedSliceSharedSliceU8.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | F:5778 ml_dsa.MuBuilder.internal | array/list or slice with zero cursor, preserve order | skip or reorder input | M |
| 253 `MutArrayI32256.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | F:8801 module_lattice.montgomery.ntt | mutable cursor; writeback requires same length or silently retains old array | lost transform writes on length mismatch | N / A |
| 260 `MutArrayU32256.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | No explicit call found | mutable cursor; writeback requires same length or silently retains old array | lost transform writes on length mismatch | N / A |
| 267 `MutArray__m256i32.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | F:1940 ml_dsa.ntt.avx2.store | mutable cursor; writeback requires same length or silently retains old array | lost transform writes on length mismatch | N / A |
| 277 `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next` | ML | F:5748 ml_dsa.MuBuilder.internal_loop.body | advance shared cursor iff in bounds | message or round omitted | H |
| 284 `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1` | ML | F:429 keccak.backends.soft.keccak_p_inline_loop0.body | advance shared cursor iff in bounds | message or round omitted | H |
| 288 `core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next` | ML | F:8746 module_lattice.montgomery.ntt_loop.body | delegate to patched IteratorIterMut.next including back function | missing in-place update | N / A |
| 294 `core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next_1` | ML | F:1903 ml_dsa.ntt.avx2.store_loop.body | delegate to patched IteratorIterMut.next including back function | missing in-place update | N / A |
| 300 `core.iter.adapters.take.Take.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | F:7403 module_lattice.montgomery.ntt_layer | adapter identity with appropriate borrow continuations | state or writeback lost | N / A |
| 306 `core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next` | ML | F:7331 module_lattice.montgomery.ntt_layer_loop0.body | bounded exact chunks; splice equal-length update; ignores short tail | different take state at exhaustion or malformed writeback | N |
| 339 `core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | F:7346 module_lattice.montgomery.ntt_layer_loop0.body | adapter identity with appropriate borrow continuations | state or writeback lost | N / A |
| 346 `core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next` | ML | F:7264 module_lattice.montgomery.ntt_layer_loop0_loop0.body | two mutable iterators; separate back functions; on exhaustion returns original pair | unequal lengths could advance differently in Rust | N; equal-length halves only |
| 366 `core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | ML | F:6691 ml_dsa.ntt.avx2.ntt | adapter identity with appropriate borrow continuations | state or writeback lost | N / A |
| 372 `core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsCollectIntoIterator.into_iter_1` | ML | F:6509 ml_dsa.ntt.avx2.ntt_loop0.body | adapter identity with appropriate borrow continuations | state or writeback lost | N / A |
| 377 `core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next_1` | ML | F:6460 ml_dsa.ntt.avx2.ntt_loop0_loop0.body | enumerate eight stored lanes with bounded counter | wrong lane index | A |
| 386 `core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator.next` | ML | F:6636 ml_dsa.ntt.avx2.ntt_loop1.body | enumerate full mutable chunks, splice exact-size writeback | wrong block or stale values | A |
| 423 `ArrayU81952.Insts.CoreConvertTryFromSharedSliceU8.try_from` | ML | F:12374 ml_dsa_65_vk_try_from | exact slice length 1952 bytes, else Err | malformed wire accepted or valid key rejected | M |
| 431 `hybrid_array.from_fn.Array_16MaybeBox_6NttVector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1UInt_9UInt_10UInt_5UTermB1B1B0.from_fn` | ML | F:975 | specialized zero 6×5×256 initial matrix, ignores closure; extracted loops populate it | nonzero or effectful initializer not modeled | SamplingSpec.expand_a_refines_vcvio / M |
| 436 `hybrid_array.from_fn.Array_7ElemBaseFieldUInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn_1` | ML | F:1204 module_lattice.montgomery.canonicalize | canonicalize: add masked q on paired lanes | noncanonical coefficients | N |
| 443 `hybrid_array.from_fn.Array_7ElemBaseFieldUInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn` | ML | F:1944 ml_dsa.ntt.avx2.store | AVX2 store preserves 32-bit representation | wrong output coefficients | A |
| 449 `ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from` | ML | F:5726 ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from | exact slice length 3309 bytes, else Err | malformed wire accepted or valid signature rejected | M |
| 457 `haSplitRef` | ML | E:468 | take/drop at proved length sum | field boundary shifts | M |
| 466 `hybrid_array.Array_23U8UInt_67UInt_68UInt_46UInt_15UInt_10UInt_5UTermB1B1B1B1B0B1.split_ref` | ML | No explicit call found | fixed prefix split 61 → 55+6 | misparsed wire fields | M |
| 470 `hybrid_array.Array_4U8UInt_47UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref` | ML | No explicit call found | fixed prefix split 3309 → 3248+61 | misparsed wire fields | M |
| 474 `hybrid_array.Array_24U8UInt_70UInt_71UInt_72UInt_73UInt_74UInt_75UInt_66UInt_54UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref` | ML | No explicit call found | fixed prefix split 3248 → 48+3200 | misparsed wire fields | M |
| 478 `hybrid_array.Array_25U8UInt_74UInt_75UInt_76UInt_77UInt_78UInt_79UInt_66UInt_54UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref` | ML | No explicit call found | fixed prefix split 3248 → 48+3200 | misparsed wire fields | M |
| 482 `hybrid_array.Array_25U8UInt_17UInt_18UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B0B1.split_ref` | ML | F:5319 ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_hint | fixed prefix split 61 → 55+6 | misparsed wire fields | M |
| 486 `hybrid_array.Array_5U8UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref` | ML | F:5579 ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig | fixed prefix split 3309 → 3248+61 | misparsed wire fields | M |
| 490 `hybrid_array.Array_27U8UInt_86UInt_87UInt_88UInt_89UInt_90UInt_91UInt_79UInt_61UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref` | ML | F:5582 ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig | fixed prefix split 3248 → 48+3200 | misparsed wire fields | M |
| 494 `hybrid_array.Array_3U8UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref` | ML | F:10625 ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.split_vk | fixed prefix split 1952 → 32+1920 | misparsed wire fields | M |
| 498 `MonoFromFn #1` | ML | F:1201 module_lattice.montgomery.canonicalize | 256 sign masks via >>31 | wrong sign or coefficient conversion | N / A |
| 503 `MonoFromFn #2` | ML | F:6642 ml_dsa.ntt.avx2.ntt_loop1.body | 8 consecutive vectors, zero default | wrong closure specialization; default can hide OOB panic | N / A |
| 510 `MonoFromFn #3` | ML | F:6501 ml_dsa.ntt.avx2.ntt_loop0.body | 8 vectors at 4i+offset, zero default | wrong closure specialization; default can hide OOB panic | N / A |
| 518 `MonoFromFn #4` | ML | F:1843 ml_dsa.ntt.avx2.coefficients | 8 dwords at 8i+j, zero default | wrong closure specialization; default can hide OOB panic | N / A |
| 528 `MonoFromFn #5` | ML | F:6155 ml_dsa.ntt.avx2.load | 256 coefficient bit-pattern casts | wrong sign or coefficient conversion | N / A |
| 533 `hybrid_array.from_fn.Array_5ElemBaseFieldUInt_12UInt_13UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn_1` | ML | No explicit call found | canonicalize: add masked q on paired lanes | noncanonical coefficients | N |
| 540 `hybrid_array.from_fn.Array_5ElemBaseFieldUInt_12UInt_13UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn` | ML | No explicit call found | AVX2 store preserves 32-bit representation | wrong output coefficients | A |
| 546 `ArrayElemBaseField256.Insts.CoreConvertAsRefArrayElemBaseField256.as_ref` | ML | F:4941 ml_dsa.hint.use_hint_inline | shared identity array view | hint input differs | M |
| 555 `spongeXorByte` | ML | E:573 | LE xor at pos/8, byte pos%8 (shared rates) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 562 `spongeGetByte` | ML | E:603 | LE read; missing word defaults to 0 (shared rates) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 568 `spongeAbsorbAux` | ML | E:595 | xor then permute at full block (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 581 `sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default` | ML | F:3291 shake.Shake.Insts.CoreDefaultDefault.default | zero cursor (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 585 `sponge_cursor.SpongeCursor.Insts.CoreCloneClone.clone` | ML | F:3452 shake.Shake.Insts.CoreCloneClone.clone | preserve position (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 589 `sponge_cursor.SpongeCursor136.absorb_u64_le` | ML | F:538 | absorb wrapper threads state and cursor (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 597 `spongeSqueezeVec` | ML | E:614 | permute before byte at position zero, wrap at rate (136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 608 `sponge_cursor.SpongeCursor136.squeeze_read_u64_le` | ML | F:594 | read output length and return updated slice (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 617 `sponge_cursor.SpongeCursor136.pos` | ML | F:3412 shake.Shake136.pad | byte position fits usize (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 621 `spongeAbsorbAux168` | ML | E:648 | xor then permute at full block (rate 168) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 634 `sponge_cursor.SpongeCursor_1.Insts.CoreDefaultDefault.default` | ML | F:3314 shake.Shake_1.Insts.CoreDefaultDefault.default | zero cursor (rate 168) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 638 `sponge_cursor.SpongeCursor_1.Insts.CoreCloneClone.clone` | ML | F:3544 shake.Shake_1.Insts.CoreCloneClone.clone | preserve position (rate 168) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 642 `sponge_cursor.SpongeCursor_1168.absorb_u64_le` | ML | F:653 | absorb wrapper threads state and cursor (rate 168) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 650 `spongeSqueezeVec168` | ML | E:667 | permute before byte at position zero, wrap at rate (168) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 661 `sponge_cursor.SpongeCursor_1168.squeeze_read_u64_le` | ML | F:711 | read output length and return updated slice (rate 168) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 670 `sponge_cursor.SpongeCursor_1168.pos` | ML | F:3503 shake.Shake_1168.pad | byte position fits usize (rate 168) | wrong XOF bytes or block boundary; relies on valid cursor | H |

### SLH-DSA external declarations

| Item (line) | Pin | Example consumer | Trusted behavior | If wrong | Check |
|---|---|---|---|---|---|
| 18 `ArraySharedSliceU81.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | SLH | F:1803 | one/two input slices as ordered list; pop head or none | hash input order or exhaustion differs | S |
| 22 `ArraySharedSliceU82.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | SLH | F:1888 | one/two input slices as ordered list; pop head or none | hash input order or exhaustion differs | S |
| 26 `core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next` | SLH | F:1752 | one/two input slices as ordered list; pop head or none | hash input order or exhaustion differs | S |
| 32 `core.array.iter.IntoIter_1.Insts.CoreIterTraitsIteratorIterator.next` | SLH | F:1837 | one/two input slices as ordered list; pop head or none | hash input order or exhaustion differs | S |
| 38 `SharedArrayU6424.Insts.CoreIterTraitsCollectIntoIterator.into_iter` | SLH | F:508 keccak.backends.soft.keccak_p_inline | 24 round constants in order; stop at end | wrong Keccak rounds | H |
| 42 `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next` | SLH | F:460 keccak.backends.soft.keccak_p_inline_loop0.body | 24 round constants in order; stop at end | wrong Keccak rounds | H |
| 50 `SharedSliceU8.Insts.CoreConvertAsRefSliceU8.as_ref` | SLH | F:622 digest.Update.chain.default | identity on an arbitrary byte slice (E:50–51) | seed or digest bytes differ | S |
| 53 `ArrayU816.Insts.CoreConvertAsRefSliceU8.as_ref` | SLH | F:2527 slh_dsa.verifying_key.PkSeed.Insts.CoreConvertAsRefSliceU8.as_ref | expose a 16-byte array as a slice in order (E:53–54) | seed or digest bytes differ | S |
| 56 `hybrid_array.Array_11U8UInt_25UInt_26UInt_27UInt_3UInt_4UTermB1B0B1B0B1.from_slice` | SLH | F:4755 slh_dsa.util.split_digest | exactly 21 bytes, otherwise panic | wrong digest split or missed panic | S |
| 61 `Usize.Insts.CoreConvertTryIntoU16.try_into` | SLH | F:1609 slh_dsa.util.base_2b_loop0.body | usize → u16 with target maximum check | overflow truncation, wrong index or context | S |
| 65 `Usize.Insts.CoreConvertTryIntoU32.try_into` | SLH | F:1526 slh_dsa.fors.index | usize → u32 with target maximum check | overflow truncation, wrong index or context | S |
| 69 `U64.Insts.CoreConvertTryIntoU32.try_into` | SLH | F:4036 slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop.body | u64 → u32 with target maximum check | overflow truncation, wrong index or context | S |
| 73 `U8.Insts.CoreConvertTryFromUsize.try_from` | SLH | F:4910 | usize → u8 with target maximum check | overflow truncation, wrong index or context | S |
| 78 `U64.Insts.CoreOpsBitNot.not` | SLH | F:384 keccak.backends.soft.keccak_p_inline_loop0_loop3_loop1.body | fixed-width 64-bit bitwise operation | Keccak state differs | H |
| 81 `U64.Insts.CoreOpsBitBitAndU64.bitand` | SLH | F:389 keccak.backends.soft.keccak_p_inline_loop0_loop3_loop1.body | fixed-width 64-bit bitwise operation | Keccak state differs | H |
| 84 `U64.Insts.CoreOpsBitBitXorU64.bitxor` | SLH | F:230 keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0.body | fixed-width 64-bit bitwise operation | Keccak state differs | H |
| 88 `core.fmt.Arguments.from_str_nonconst` | SLH | No explicit call found | unit formatting stub; panic diagnostics excluded | observable formatting effects not represented | S; no diagnostic comparison |
| 92 `Unit.Insts.CoreFmtDebug` | SLH | No explicit call found | unit formatting stub; panic diagnostics excluded | observable formatting effects not represented | S; no diagnostic comparison |
| 96 `u32ToBeBytes` | SLH | E:132 | 4 bytes, most significant first (E:96–100) | wrong field order or length | D |
| 102 `u64ToBeBytes` | SLH | E:133 | 8 bytes, most significant first (E:102–110) | wrong field order or length | D |
| 112 `mkAdrsSlice` | SLH | E:135 | construct a slice given proof that the input list has length 32 bytes (E:112–113) | wrong field order or length | D |
| 115 `zerocopy.byteorder.U32BigEndian.set` | SLH | F:2050 slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1.body | replace or copy numeric field; endian conversion deferred | stale address field | D |
| 119 `zerocopy.byteorder.U64BigEndian.set` | SLH | F:4042 slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop.body | replace or copy numeric field; endian conversion deferred | stale address field | D |
| 123 `zerocopy.byteorder.U32.Insts.CoreCloneClone.clone` | SLH | F:847 slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone | replace or copy numeric field; endian conversion deferred | stale address field | D |
| 127 `zerocopy.byteorder.U64.Insts.CoreCloneClone.clone` | SLH | F:851 slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone | replace or copy numeric field; endian conversion deferred | stale address field | D |
| 131 `zerocopy.IntoBytes.as_bytes.default` | SLH | F:980 slh_dsa.address.ForsRoots.Insts.CoreConvertAsRefSliceU8.as_ref | BE layer/tree/type + ForsRoots: key, pad64 | address/domain bytes differ | D |
| 137 `zerocopy.IntoBytes.as_bytes_1.default` | SLH | F:961 slh_dsa.address.ForsTree.Insts.CoreConvertAsRefSliceU8.as_ref | BE layer/tree/type + ForsTree: key, height, index | address/domain bytes differ | D |
| 144 `zerocopy.IntoBytes.as_bytes_2.default` | SLH | F:923 slh_dsa.address.WotsPk.Insts.CoreConvertAsRefSliceU8.as_ref | BE layer/tree/type + WotsPk: key, pad64 | address/domain bytes differ | D |
| 150 `zerocopy.IntoBytes.as_bytes_3.default` | SLH | F:942 slh_dsa.address.HashTree.Insts.CoreConvertAsRefSliceU8.as_ref | BE layer/tree/type + HashTree: pad32, height, index | address/domain bytes differ | D |
| 157 `zerocopy.IntoBytes.as_bytes_4.default` | SLH | F:905 slh_dsa.address.WotsHash.Insts.CoreConvertAsRefSliceU8.as_ref | BE layer/tree/type + WotsHash: key, chain, hash | address/domain bytes differ | D |
| 165 `spongeXorByte` | SLH | E:183 | LE xor at pos/8, byte pos%8 (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 172 `spongeGetByte` | SLH | E:209 | LE read; missing word defaults to 0 (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 178 `spongeAbsorbAux` | SLH | E:201 | xor then permute at full block (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 191 `sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default` | SLH | F:779 | zero cursor (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 195 `sponge_cursor.SpongeCursor136.absorb_u64_le` | SLH | F:42 | absorb wrapper threads state and cursor (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 203 `spongeSqueezeVec` | SLH | E:220 | permute before byte at position zero, wrap at rate (136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 214 `sponge_cursor.SpongeCursor136.squeeze_read_u64_le` | SLH | F:640 | read output length and return updated slice (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
| 223 `sponge_cursor.SpongeCursor136.pos` | SLH | F:750 _root_.slh_dsa_extract_harness.shake.Shake136.pad | byte position fits usize (rate 136) | wrong XOF bytes or block boundary; relies on valid cursor | H |
