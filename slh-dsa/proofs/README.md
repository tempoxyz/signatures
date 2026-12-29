# SLH-DSA Formal Verification Proofs (`slh-dsa/proofs`)

Every proof suite in this directory targets either the **in-repo `tempoxyz/signatures` `slh-dsa` crate** (`slh-dsa/src/`) or the **FIPS 205 / VCVio / QROM cryptographic specifications and security reductions**. All external crate baselines and `bv_decide`-dependent proofs have been removed.

## Proof Inventory & Target Classification

### (a) In-Repo `slh-dsa` — Charon + Aeneas Lean 4 Extraction (Portable `keccak_backend = "soft"` Snapshot)
Theorems proved over the Aeneas Lean 4 extraction of `tempoxyz/signatures`'s `slh-dsa` crate (`slh-dsa/src/`).

**Scope & Drift Status:**
- Extraction compiles with `RUSTFLAGS='--cfg keccak_backend="soft"'`, covering the **portable Keccak build only** (not the shipped SIMD/parallel Keccak backends).
- `lean-extracted/SlhDsaExtracted/{Types,Funs}.lean` is currently a **pre-`b2/first-block-iter` snapshot** of `tempoxyz/signatures/slh-dsa/src/` (still containing the earlier `run_first_block` and `find_next_chain` helpers in `Funs.lean` and `ChainsSpec.lean`, which were refactored in `pq/main` into `Many::run`, `Chains::run`, and `Backend::get_par_f1600_first_block`).
- Live re-extraction against current `pq/main` (`extract-harness/Cargo.toml` patched to `tempoxyz/sponges` `b2/first-block-iter`) succeeds in **Charon `--monomorphize`**, but is currently **blocked in Aeneas** (`2e3d4488` + patches `0001..0032`) by 5 translation issues:
  1. `keccak::backends::Backend::get_par_f1600_first_block` (`keccak/src/backends.rs:136`): function pointers not supported yet.
  2. `slh_dsa::hashes::shake::{load,store}` (`slh-dsa/src/hashes/shake.rs:28-30, 37-39`): internal error in `interp/Interp.ml:686` on `.zip()` over slice chunk iterators.
  3. `slh_dsa::hashes::shake::Many::run` (`slh-dsa/src/hashes/shake.rs:93-95`, `W=2,3,4`): loop fixed point failed in 2 iterations.
  4. `slh_dsa::hashes::shake::Chains::run` (`slh-dsa/src/hashes/shake.rs:164-166`, `W=2,3,4`): loop fixed point failed in 2 iterations.
  5. `slh_dsa::hashes::HInput::children` (`slh-dsa/src/hashes.rs:30`): non-endable abstraction error returning a tuple of shared references.

| Directory | Verified Target | Theorems & Axioms | Gate Command |
|---|---|---|---|
| `lean-extracted/` (+ `extract-harness/`, `aeneas-patches/`) | `tempoxyz/signatures` `slh-dsa` crate (portable `keccak_backend = "soft"` snapshot; pre-`b2/first-block-iter`) extracted via Charon `--monomorphize` + patched Aeneas (patches `0001`–`0032`) | **62** audited theorems covering end-to-end `SLH-DSA-SHAKE-128s` verification refinement and unconditional panic freedom against VCVio `SLHDSA.External.verifyPureWire` and `SLHDSA.External.verifyInternalWire` at `SLHDSA.Concrete.approvedWireCodec` / `approvedPrimitives`, plus `SigningKey::ct_eq`, `PartialEq`, `Shake128s`/`Sha2_128s` serialization roundtrips, and **18** modeled optimization/CT theorems in `StackEquiv.lean`. All external models are documented in `lean-extracted/TRUSTED.md`. Axioms strictly `{propext, Classical.choice, Quot.sound}`; 0 `sorry`, 0 `bv_decide`. | `SKIP_EXTRACT_CHECK=1 ./slh-dsa/proofs/lean-extracted/check.sh` |

### (b) Live `tempoxyz/signatures` `slh-dsa` — Compiled x86-64 ELF Binary, CT Trace & Cross-ELF Equivalence
Theorems and differential checks proved directly over **compiled x86-64 machine code** reproducibly built from the **live in-repo `tempoxyz/signatures` `slh-dsa` crate**:

| Directory | Verified Target & Exact Pinned Hashes | Theorems & Axioms | Gate Command |
|---|---|---|---|
| `lean-bin-x86/slhdsa-rustcrypto/` | `slh_dsa::SigningKey::<Shake128s>::ct_eq` (`slhdsa_rustcrypto_sk_ct_eq`, 278 B, 82 insns, `rustc 1.99.0`, Janus `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`)<br>• **Load-image SHA-256 (allocated sections)**: `e7b057d946881ecf73b4de0f7005d2bd1201ca8fa505d8ae103e9adbc9302f00`<br>• **Whole-ELF SHA-256**: `a54b3fbdb7d2954f453ab7ebbb43108aa0b1f66106eedc6f851d30ed9cc14bf4`<br>• **Code SHA-256**: `938a4582236b246dbefc1ed5d48f6b059b4a8859349247163d03e8c8db7b82af` | 8 headline theorems (`sk_ct_eq_correct`, `sk_ct_eq_trace`, `ct_trace_eq`, `sk_ct_eq_nonvacuous`, `ct_trace_eq_nonvacuous`, `CtTrace.runTrace_agrees_with_run`, `runSym_sound`, `checkSym_ok`). Proves functional correctness, System V ABI framing, and binary-level constant-time architectural leakage trace equality. Axioms strictly `{propext, Classical.choice, Quot.sound}`; 0 `bv_decide`. Includes reproducible double-build, 3,029 native differential tests, unmutated temp baseline, and 4 negative controls. | `python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py` |
| `lean-bin-x86/slhdsa-awslc-equiv/` | Compiled AWS-LC SLH-DSA SHAKE vs `tempoxyz/signatures` `slh-dsa` ADRS encoding ELFs + full `sign`/`verify` cross-ELF differential harness | 2 ELF-to-ELF kernel equivalence theorems (`AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_wots`, `AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_fors`) under Janus x86-64 semantics with only `{propext, Quot.sound}`, plus live `sign_verify_equiv/` cross-ELF differential tests. | `python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/check.py` |
| `lean-bin-x86/slhdsa-vg-equiv/` | Cross-ELF differential equivalence between `tempoxyz/signatures` `slh-dsa` and `pyca/verified-garbage` | Byte-exact keygen, deterministic `sign`, bidirectional `verify`, `verify_batch_each`, and negative controls across SHA2-128s, SHAKE-128s, SHAKE-128f, and SHAKE-256s. | `cargo run --release --manifest-path slh-dsa/proofs/lean-bin-x86/slhdsa-vg-equiv/Cargo.toml` |

### (c) FIPS 205 Specification, VCVio Classical Security Reductions, and QROM Proofs
Formal FIPS 205 specifications and classical/quantum cryptographic security reductions (independent of any external Rust crate):

| Directory | Scope | Gate Command |
|---|---|---|
| `lean/` | Executable FIPS 205 Lean 4 spec (`Spec/`, cross-checked on all 12 parameter sets against NIST ACVP vectors in `vectors/`) | `cd slh-dsa/proofs/lean && lake build Spec` |
| `security/` | VCVio classical EUF-CMA / SUF-CMA security reductions (`Link/`, `Reduction/`, `E2E/`, `MLink/`, `MReduction/`), ideal-compression closed bounds (`Ideal/`, `MIdeal/`), and `Upstream/` staging checks | `./slh-dsa/proofs/security/scripts/check.sh` |
| `quantum/` | Quantum Random Oracle Model (QROM) security proofs for SLH-DSA | `./slh-dsa/proofs/quantum/scripts/check-integration.sh` |

## Tool Dependencies (Fetched on Demand)
- **Patched Aeneas Lean library** (`.tools/aeneas`): `./slh-dsa/proofs/scripts/setup-aeneas-lean.sh` (clones Aeneas `2e3d4488` and applies `aeneas-patches/0001..0032`).
- **Pinned Janus x86-64 semantics** (`.tools/Janus`): `./slh-dsa/proofs/lean-bin-x86/setup-janus.sh` (clones `Giulio2002/Janus` @ `119fccca` and builds `Janus`).
- **Pinned VCVio** (`.tools/VCVio-upstream`): `./slh-dsa/proofs/scripts/setup-vcvio.sh` (clones `tempoxyz/VCVio` @ `836385b6452c73270942f435f0493415214b3cc7`, pinned in `vcvio.rev`).
