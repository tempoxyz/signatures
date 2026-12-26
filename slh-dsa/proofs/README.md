# SLH-DSA Formal Verification Proofs (`slh-dsa/proofs`)

This directory houses four distinct categories of Lean 4 formal proofs. Every suite below is labeled honestly by **what artifact its theorems actually cover**.

## Proof Inventory & Target Classification

### (a) Live RustCrypto `slh-dsa` — Charon + Aeneas Lean 4 Extraction (Portable `keccak_backend = "soft"` Build Only)
Theorems proved directly over the Aeneas Lean 4 extraction of the **live in-repo RustCrypto `slh-dsa` crate** (`slh-dsa/src/`).

**Scope:** Extraction compiles with `RUSTFLAGS='--cfg keccak_backend="soft"'`, so the proofs in `lean-extracted/` cover the **portable Keccak build only** (they do **not** cover the shipped SIMD/parallel Keccak backends).

| Directory | Verified Target | Theorems & Axioms | Gate Command |
|---|---|---|---|
| `lean-extracted/` (+ `extract-harness/`, `aeneas-patches/`) | Live RustCrypto `slh-dsa` crate (portable `keccak_backend = "soft"` build) extracted via Charon `--monomorphize` + patched Aeneas (patches `0001`–`0032`; 194/194 transparent + 190/190 opaque functions) | **62** audited theorems covering end-to-end `SLH-DSA-SHAKE-128s` verification refinement and unconditional panic freedom against VCVio `SLHDSA.External.verifyPureWire` and `SLHDSA.External.verifyInternalWire` at `SLHDSA.Concrete.approvedWireCodec` / `approvedPrimitives` (decoding, Keccak/SHAKE256, `H_msg`/`T_l`/`F`/`H`, batched `f_chains`/`f_many`/`h_many`, FORS, WOTS+, XMSS, hypertree, context framing), plus `SigningKey::ct_eq`, `PartialEq`, and `Shake128s`/`Sha2_128s` serialization roundtrips. All external models are documented in `lean-extracted/TRUSTED.md`. Axioms strictly `{propext, Classical.choice, Quot.sound}`; 0 `sorry`. | `./slh-dsa/proofs/lean-extracted/check.sh` |

### (b) Live RustCrypto `slh-dsa` — Compiled x86-64 ELF Binary & CT Trace Proof
Theorems proved directly over the **compiled x86-64 machine code** reproducibly built from the **live in-repo RustCrypto `slh-dsa` crate** (with `keccak` patched to `tempoxyz/sponges` `keccak/first-block`):

| Directory | Verified Target & Exact Pinned Hashes | Theorems & Axioms | Gate Command |
|---|---|---|---|
| `lean-bin-x86/slhdsa-rustcrypto/` | `slh_dsa::SigningKey::<Shake128s>::ct_eq` (`slhdsa_rustcrypto_sk_ct_eq`, 278 B, 82 insns, `rustc 1.99.0`, Janus `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`)<br>• **Load-image SHA-256 (allocated sections)**: `e7b057d946881ecf73b4de0f7005d2bd1201ca8fa505d8ae103e9adbc9302f00`<br>• **Whole-ELF SHA-256**: `a54b3fbdb7d2954f453ab7ebbb43108aa0b1f66106eedc6f851d30ed9cc14bf4`<br>• **Code SHA-256**: `938a4582236b246dbefc1ed5d48f6b059b4a8859349247163d03e8c8db7b82af` | 8 headline theorems (`sk_ct_eq_correct`, `sk_ct_eq_trace`, `ct_trace_eq`, `sk_ct_eq_nonvacuous`, `ct_trace_eq_nonvacuous`, `CtTrace.runTrace_agrees_with_run`, `runSym_sound`, `checkSym_ok`). Proves functional correctness, System V ABI framing, and binary-level constant-time architectural leakage trace equality. Axioms strictly `{propext, Classical.choice, Quot.sound}`. Includes reproducible double-build, 3,029 native differential tests, unmutated temp baseline, and 4 negative controls. | `python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py` |

### (c) Pinned `rust-pq` Reference ELFs (Historical Baselines)
These suites verify **checked-in machine-code artifacts** compiled from the external `rust-pq` (`slhdsa`) crate — they do **not** compile or verify the in-repo RustCrypto `slh-dsa` crate. Their machine-code bytes or ELF binaries are checked into the repository and verified in Lean 4 against pinned ISA semantics:

| Directory | Pinned `rust-pq` Artifact & Hash | ISA Semantics | Gate Command |
|---|---|---|---|
| `lean-bin-x86/keccak-permute/` | `slhdsa::shake256::permute` (1,382 B, 348 insns, checked into `KeccakX86/Code.lean`, load SHA-256 `088df174…`) | Janus x86-64 (`119fccca`) | `python3 -I -B slh-dsa/proofs/lean-bin-x86/keccak-permute/check.py` |
| `lean-bin-x86/keccak-avx512/` | `slhdsa::shake256::stream_x86::absorb` (1,172 B, 180 EVEX insns, checked into `KeccakAvx/Code.lean`, load SHA-256 `9dc57c5d…`) | Janus x86-64 (`119fccca`) | `python3 -I -B slh-dsa/proofs/lean-bin-x86/keccak-avx512/check.py` |
| `lean-bin-x86/sha256-shani/` | `rust_pq_sha256_compress` (835 B, 184 SHA-NI insns, checked into `Sha256X86/Code.lean`, load SHA-256 `136d6676…`) | Janus x86-64 (`119fccca`) | `python3 -I -B slh-dsa/proofs/lean-bin-x86/sha256-shani/check.py` |
| `lean-bin-x86/slhdsa-harness/` | Freestanding `rust-pq` SLH-DSA ELF (checked into `HarnessX86/{Code,Image}.lean`, load SHA-256 `28c8f617…`; 6/6 SHAKE keygen whole-process proofs) | Janus x86-64 (`119fccca`) + Linux syscall model | `python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-harness/check.py` |
| `lean-bin/` | Checked-in AArch64 ELFs `bin/keccak-driver.elf` (`8a20c03b…`) & `bin/slhdsa-harness.elf` (`ae89adf4…`) | DeepMind `arm64-semantics` | `./slh-dsa/proofs/lean-bin/check.sh` |
| `lean-binary/` | Checked-in AArch64 `sha256::compress_portable` words (`RpqBinary/Program.lean`, ELF SHA-256 `2494eebb…`) + Arm Sail bridge | Hand AArch64 model + Arm Sail | `./slh-dsa/proofs/lean-binary/scripts/check-binary-compress.sh`<br>`./slh-dsa/proofs/lean-binary/scripts/check-binary-sail.sh` |
| `arch-cosim-sail/` | Equivalence of `Aeneas.Std.CoreArch.Raw.AArch64` models to Arm Sail | Arm Sail (Lean translation) | `./slh-dsa/proofs/arch-cosim-sail/check-arm-sail.sh` |

### (d) Lean 4 Functional, Constant-Time, VCVio Security, and QROM Models
Formal FIPS 205 specifications, Aeneas functional/CT proofs for the `rust-pq` extraction, and classical/quantum cryptographic security reductions:

| Directory | Scope | Gate Command |
|---|---|---|
| `lean/` | Executable FIPS 205 Lean 4 spec (`Spec/`, cross-checked on all 12 sets against NIST ACVP in `vectors/`), `ProofCommon/`, and Aeneas functional & CT proofs of the `rust-pq` `slhdsa` crate | `./slh-dsa/proofs/scripts/check-lean-axioms.sh lean` |
| `lean-hw/` | Hardware-accelerated `hw-sha2` `rust-pq` extraction, `CoreArchBridge`, and ARM intrinsic wrapper vector tests (`vectors/arm-wrappers.txt`) | `./slh-dsa/proofs/scripts/check-lean-axioms.sh lean-hw` |
| `security/` | VCVio classical EUF-CMA / SUF-CMA security reductions, multi-set ME2E generators (templates vendored in `security/ME2E/gen/templates/`), ideal-compression closed bounds (`MIdeal/`), and `Upstream/` staging checks | `./slh-dsa/proofs/security/scripts/check.sh` |
| `security-hw/` | VCVio classical security proofs lifted over the `lean-hw` `hw-sha2` translation | `./slh-dsa/proofs/security-hw/scripts/check.sh` |
| `quantum/` | Quantum Random Oracle Model (QROM) security proofs for SLH-DSA | `./slh-dsa/proofs/quantum/scripts/check-integration.sh` |

## Tool Dependencies (Fetched on Demand)
- **Patched Aeneas Lean library** (`.tools/aeneas`): `./slh-dsa/proofs/scripts/setup-aeneas-lean.sh` (clones Aeneas `2e3d4488` and applies `aeneas-patches/0001..0032`).
- **Pinned Janus x86-64 semantics** (`.tools/Janus`): `./slh-dsa/proofs/lean-bin-x86/setup-janus.sh` (clones `Giulio2002/Janus` @ `119fccca` and builds `Janus`).
- **Pinned VCVio** (`.tools/VCVio-upstream`): `./slh-dsa/proofs/scripts/setup-vcvio.sh` (clones `tempoxyz/VCVio` @ `836385b6452c73270942f435f0493415214b3cc7`, pinned in `vcvio.rev`).
