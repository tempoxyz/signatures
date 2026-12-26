# security

Machine-checked security results for the six SHA-2 and six SHAKE parameter sets of SLH-DSA (Lean 4.36.0, Mathlib
v4.36.0), attached to the verified Rust crate `../rust` (portable build; `../security-hw` compiles the
same files against the `hw-sha2` build). One Lake project; every library is a default target, so
`lake build` builds all of it (about 4 minutes from scratch on a 36-core machine, dependencies prebuilt).

This workspace supplies the classical security and Rust correspondence proofs. The project’s conditional post-quantum unforgeability theorem also requires the quantum reduction in the sibling workspace. Its twelve assumptions concern the fixed hash functions at the resources used by the constructed quantum adversaries. [Project security claim](../README.md#security) · [Quantum theorem](../quantum/Integration/SlhDsaFixedPrimitiveWitness.lean)

- `MLink`: the parameterised FIPS 205 transcription (`../lean/Spec`) equals VCVio's executable scheme at
  `approvedPrimitives` for each set (keygen, sign, verify; internal and pure; byte level; SHA-256/SHA-512,
  HMAC, MGF1), plus the random-oracle bound and conformance.
- `MReduction`: the standard-model reduction of `Reduction` instantiated at the six sets: SUF/EUF
  headlines, linear forms, deterministic/hedged corollaries, resources with numerals, audit of which SHA
  function each game is about.
- `ME2E`: the verified Rust functions `sets.sha2_<set>.slh_*` are the byte-level scheme cores;
  `ME2E.sha2_<set>.rust_security` etc.; the interface functions `sets.sha2_<set>.{keygen, sign,
  sign_deterministic, verify}` likewise (`ME2E.sha2_<set>.api_pure_security`, …); the random-oracle theorem for
  the context-string interface (`ME2E.sha2_<set>.pure_rom_security`, `rust_pure_rom_security_bytes`,
  `api_pure_rom_security(_bytes)`); for 128s also the forms for forgers over a general sampling
  spec (`ME2E.sha2_128s.rust_securityG`, …, `api_pure_securityG`; `STATUS.md` §5b).
- For SLH-DSA-SHA2-128s, `MIdeal` provides the closed ideal-compression bound of `Ideal` attached to
  `sets.sha2_128s.*`: `MIdeal.sha2_128s.rust_ideal_security_closed_tight8` (`slh_*_internal`),
  `rust_ideal_security_closed_pure_tight8` (`slh_keygen_internal`, `slh_sign`, `slh_verify`),
  `api_ideal_security_closed_pure_tight8` (`keygen`, `sign`, `sign_deterministic`, `verify`). Each is the
  single-set tree's `Ideal.*_tight8` statement with the Rust names renamed and the real scheme spelled at
  `Sha2Set.s128s` (textual check `scripts/check_ideal128s.py`); the bound is the same proved bound, about
  the ideal-model scheme only. `STATUS.md` §5.
- For SHA2-128f, the [pure-byte classical forgery bounds](MIdeal/Sha2_128f.lean) cover both strong and existential unforgeability in the shared-table model under explicit query and message budgets.
- Generic libraries, which the four above build on (they import nothing of `Spec` or `Slhdsa`):
  - `Reduction` (`Reduction/**`): the standard-model SUF-CMA / EUF-CMA reduction for SLH-DSA (no random
    oracle) for any parameter set and primitive bundle, with its SHA2-128s instances at `Link.vp`,
    `Link.prims`; `Reduction/Open` (open-program forms of the adversaries) and `Reduction/Gen` (forgers over
    a general sampling spec). Games, adversaries, resources: `REDUCTION_STATUS.md`, `status/FINAL3.md`.
  - `Ideal` (`Ideal/**`): the ideal-compression-function analysis of SLH-DSA-SHA2-128s: with SHA-256's
    compression function a random table, each of the twelve assumptions of the reduction bounded in the
    adversary's own queries, and the composed bounds `suf/euf_ideal_closed(_tight8)`, `…_pure_…`.
    `IDEAL_STATUS.md`, `status/TIGHT.md`.
  - `Link` (`Link/{Basic,Hash,Verify,Sha256,Security}.lean`): the SHA2-128s vocabulary they are stated
    in (`Link.vp`, `Link.prims`, decoders, word packing) and VCVio's random-oracle bound at 128s.
  - `E2E` (`E2E/{GuardedRom,CodedRom}.lean`): a scheme behind a partial message encoding / seen through
    encodings, over any oracle interface; used by `ME2E/PureRom.lean`.

Read `STATUS.md` (statements, the stand-ins that replaced the single-set `Link` files, what was deleted
when the single-set tree was removed on 2026-11-22). `REDUCTION_STATUS.md`, `IDEAL_STATUS.md` and
`status/` are the single-set development's documents (`status/README.md`).

## Dependencies

- VCVio: upstream `https://github.com/Verified-zkEVM/VCVio`, at the commit in
  [`../vcvio.rev`](../vcvio.rev), checked out at `../.tools/VCVio-upstream` (path dependency;
  `../scripts/setup-vcvio.sh` fetches it, `../scripts/check-vcvio-pin.sh` checks it). `packagesDir` in `lakefile.toml` points at that clone's `.lake/packages`, so its Mathlib
  checkout and cache are shared.
- Aeneas Lean backend: `../.tools/aeneas/backends/lean`, already built by the `../lean` project.
- Both pin Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). `lake-manifest.json` is checked
  in; if it is regenerated with `lake update`, make sure the Mathlib revision stays at `v4.36.0`.

## Reproduction

```sh
export PATH=$HOME/.elan/bin:$PATH
cd <repo>/.tools
git clone https://github.com/Verified-zkEVM/VCVio VCVio-upstream
git -C VCVio-upstream checkout "$(cat ../vcvio.rev)"
(cd VCVio-upstream && lake exe cache get)      # Mathlib cache
cd ../security
lake build                                     # everything
scripts/check.sh                               # generators, build, placeholder grep, 232 axiom reports,
                                               # axiom sweep, kernel-bypass ban, fixtures,
                                               # definition-level checks
```

Besides the headline reports, `scripts/check.sh` runs [`../scripts/axiom-sweep.sh`](../scripts/axiom-sweep.sh). It imports every module of the eight libraries and of `Spec` and `Slhdsa`, about 30,000 declarations, and fails if any of them depends on an axiom other than `propext`, `Classical.choice` or `Quot.sound`. It also runs [`../scripts/kernel-bypass-ban.sh`](../scripts/kernel-bypass-ban.sh), which rejects `debug.skipKernelTC`, `addDeclWithoutChecking`/`addDeclCore`, `ofReduceBool`/`ofReduceNat`, `implemented_by`, `extern` and `unsafe` outside comments.

[`Fixtures.lean`](Fixtures.lean) writes out the statements of nine headline theorems in full (the SHA-2 and SHAKE reductions, the random-oracle bound, the resource form, and the SHA2-128s Rust, pure-mode, API and ideal-compression statements), each proved by applying its theorem. A change that weakens one of these statements fails step 7 of `scripts/check.sh` until the fixture is changed with it, so the weakening shows up as a diff of `Fixtures.lean`.

The four files in [`audit/`](audit) follow the definition bodies of the reduction adversaries (never proofs) and list every choice principle and eager sampling table they reach. Step 8 runs them and compares the output with the recorded `.out` file beside each. Only the controls and the bound functions are flagged.

`scripts/check.sh` reads the single-set tree's statements from git commit `26aa3d8` (the templates of the
ME2E generators and of the MIdeal textual check), so it needs the repository's history.

## SHAKE security

For 128s, 128f, 192s, 192f, 256s and 256f, [the Rust theorems](ME2E/ShakeRust.lean) identify extracted key generation, internal signing and verification, and pure context-string signing and verification with the byte-level cores in the security games. Keys have the specified lengths. The pure-interface corollaries assume the existing machine-length bound for constructing the context-prefixed message. Internal signing and verification accept arbitrary message slice lengths.

[The concrete reduction](MReduction/Shake.lean) bounds classical existential and strong forgery advantages by twelve explicit primitive-attack terms, for both the internal and pure byte-string schemes. [The primitive bundle](MLink/ShakePrimitives.lean) uses the same executable SHAKE256 as the Rust refinement and the full 32-byte FIPS address. A numerical estimate for the deployed sponge still requires assumptions about those primitive attacks.

[The Rust SHAKE theorems](ME2E/ShakeAllSets.lean) restate VCVio's single byte-string random-oracle bounds for the Rust functions: `rust_shake_sufCma` covers every set, for any signing randomness and for hedged signing. They need no proof replay, for two reasons. VCVio's SHAKE256 is the Rust refinement's SHAKE256 ([`KeccakEq.shake256_eq`](MLink/KeccakEq.lean)), so its SHAKE primitive bundle is ours ([`primitives_eq`](MLink/ShakeVCVio.lean)). And VCVio's conformance theorem identifies the oracle game, answered by SHAKE256, with FIPS 205's SHAKE algorithms; the extracted functions compute those algorithms. At SHAKE-128s, [`rust_shake128s_sufCma_127`](ME2E/ShakeFips205.lean) and `rust_shake128s_wire_sufCma_127` do the same for VCVio's 127-bit pure-mode theorem and its fixed-context wire bound `(qh + qs + 3929) / 2^127`. The ideal probabilities concern a randomly sampled oracle. Quantum-query adversaries are outside these games.
