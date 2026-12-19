# Phase 1 Extraction Report (Charon + Aeneas Go/No-Go)

## Commands & Pinned Tooling
- **Scripts:** `ml-dsa/proofs/scripts/extract.sh`, `slh-dsa/proofs/scripts/extract.sh`
- **Aeneas:** `2e3d4488280bb8a95411db81019a7854a784861f` + `aeneas-patches/0001..0029` (`f4cbdae1`)
- **Mode:** `charon cargo --monomorphize --start-from-pub --unbind-item-vars ...` (generic `--preset=aeneas` without `--monomorphize` times out on `typenum` + `hybrid-array` deeply generic parameter sets; `--monomorphize` is incompatible with `--no-gen-tuple-structs`, `--ops-to-function-calls`, and `--index-to-function-calls`).

## ML-DSA-65 `verify_internal` + `Signature::try_from` Extraction Results
- **Extracted:** **305/305** transparent functions processed; **295/305** have complete Lean 4 bodies with **zero `ml_dsa`/`keccak`/`shake`/`module_lattice` axioms** when `--opaque ctutils --opaque hybrid_array --opaque sponge_cursor` is passed.
- **Complete bodies emitted for:** `VerifyingKey<MlDsa65>::verify_internal`, `raw_verify_mu`, `Signature<MlDsa65>::decode`, `Signature<MlDsa65>::try_from`, `split_sig`, `decode_z`, `sample_in_ball`, `use_hint_inline`, `use_hint_polynomial`.
- **Exact remaining 10 `sorry` bodies (5 unique Aeneas errors):**
  1. `ml_dsa::hint::Hint::bit_unpack` — `slice::Windows::all` closure signature.
  2. `ml_dsa::hint::Hint::use_hint` — `iter().zip(iter_mut())` mutable-region iterator adapter.
  3. `ml_dsa::ntt::dot_minus_portable` — labeled outer-loop `break`.
  4. `ml_dsa::ntt::avx2::{load, store, dot_minus}` & `keccak::backends::x86::times4::splat` — raw pointer casts & AVX2 context match.
  5. `module_lattice::encoding::{pack, unpack}` & `Elem::add` — `module-lattice` closure/arithmetic lowering.

## SLH-DSA-SHAKE-128s `slh_verify_internal` + `Signature::try_from` Extraction Results
- **Full `slh_verify_internal_bytes`:** **575/587** transparent functions extracted (including `fors_pk_from_sig`, `wots_pk_from_sig`, `xmss_pk_from_sig`, `ht_verify`).
- **Exact remaining blockers:**
  1. `slh_dsa::hashes::shake::Chains::run` — loop fixed-point convergence (> 2 iterations).
  2. `ForsSignature::try_from` / `HypertreeSig::try_from` — `chunks().map().collect()` emits `Iterator.map.default` / `Iterator.collect.default` without explicit trait-instance arguments under `--monomorphize`.
  3. `keccak::Keccak::with_backend` & `sponge_cursor::u64_le_utils` — closure-generic backend dispatch and raw-pointer LE copies.

## Spec Gaps Closed in VCVio
- Opened `tempoxyz/VCVio#7` adding:
  - `LatticeCrypto/MLDSA/Concrete/PureSpec.lean` (`pkDecodeChecked`, pure-Lean `pureShakePrimitives` over `VCVio.Algorithms.Keccak`, and `mldsaVerifyInternalBytes`).
  - `HashSig/SLHDSA/Concrete/VerifyBytes.lean` (`slhVerifyInternalBytes` & `slhVerifyPureBytes`).
