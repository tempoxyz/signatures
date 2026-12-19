# Phase 1 Extraction Report (Charon + Aeneas Go/No-Go)

## Commands & Pinned Tooling
- **Scripts:** `ml-dsa/proofs/scripts/extract.sh`, `slh-dsa/proofs/scripts/extract.sh` (both support `--check` drift verification)
- **Aeneas:** `2e3d4488280bb8a95411db81019a7854a784861f` + `aeneas-patches/0001..0030`
  - Patch `0030` adds `WrappingNeg` (`Neg OWrap` -> `Std.<Int>.wrapping_sub 0#<ty>`) and automatic `MonoDefault` instance generation for pure monomorphized structs (including 1-field tuple-struct aliases).
- **Mode:** `charon cargo --monomorphize --start-from-pub --unbind-item-vars ...` + `aeneas -backend lean -core-arch -split-files`.

## ML-DSA-65 `verify_internal` + `Signature::try_from` Extraction Results
- **Status: GO — ALL 5 Phase 1 blockers fixed.**
- **Full `MlDsa65::verify_internal` + `Signature::try_from` call tree:** **432/432** transparent functions extract with **0 `sorry`** and **0 `ml_dsa` / `module_lattice` / `keccak` / `shake` / `hybrid_array` axioms**.
  - Blocker 1 (`Hint::bit_unpack`): rewritten with plain `while` loops (`check_hint_cuts`, `check_hint_zero_tail`, `unpack_poly_hints`).
  - Blocker 2 (`Hint::use_hint`): rewritten with plain `for i in 0..P::K::USIZE`.
  - Blocker 3 (`ntt::dot_minus_portable`): rewritten with plain indexed loops.
  - Blocker 4 (`ntt::avx2::{load, store, dot_minus, inverse_zeta, Lanes::new}`, `keccak::backends::x86::times4::splat`): fixed via `-core-arch`, patch `0030` (`WrappingNeg`), and plain indexed loops in `avx2::dot_minus`.
  - Blocker 5 (`BitPack::unpack`, `module_lattice::encoding::{pack, unpack}`, `Vector::infinity_norm`): fixed via plain indexed `simple_bit_pack` / `simple_bit_unpack` / `BitPack::unpack` / `infinity_norm`.
- **Checked-in `MlDsaExtracted` gate (`ml-dsa/proofs/lean-extracted/check.sh`):** **187/187** transparent functions, **0 `sorry`**, **0 `TypesExternal`**, **43/43** audited theorems (including `ml_dsa_65_sig_try_from_bad_len`, `ml_dsa_65_sig_decode_rejects_bad_hint`, `ml_dsa_65_sig_decode_rejects_large_z_norm`) using only `[propext, Classical.choice, Quot.sound]`.

## SLH-DSA-SHAKE-128s `Signature::try_from` & `slh_verify_internal` Extraction Results
- **Status: GO — ALL Phase 1 blockers fixed.**
- **Full `SLH-DSA-SHAKE-128s::try_verify_with_context` + `Signature::try_from` call tree (portable `keccak_backend="soft"`):** **183/183** transparent functions extract with **0 `sorry`** and **0 errors** (including `fors_pk_from_sig`, `wots_pk_from_sig`, `xmss_pk_from_sig`, `ht_verify`, `h_msg`, `Chains::run`, `f_many`, `h_many`, `t`).
  - Blocker 1 (`ForsSignature::try_from`, `HypertreeSig::try_from`, `Signature::try_from`): plain indexed loops + patch `0030` auto-`MonoDefault`.
  - Blocker 2 (`hashes::shake::Chains::run`, `load`, `store`, `h_msg`): split lifetimes `<'a, 'b>`, plain indexed loops, `find_next_chain`, and recursive `update_msg_parts`.
  - Blocker 3 (`keccak::with_backend` / `get_par_f1600_first_block` / `Shake::direct`): portable `#[cfg(keccak_backend = "soft")]` path routes directly through `Shake256` with zero function pointers and zero production SIMD fast-path changes.
- **Checked-in `SlhDsaExtracted` gate (`slh-dsa/proofs/lean-extracted/check.sh`):** **85/85** transparent functions, **0 `sorry`**, **0 external axioms**, **22/22** audited theorems (including `shake128s_sig_try_from_bad_len`, `sha2_128s_sig_try_from_bad_len`) using only `[propext, Classical.choice, Quot.sound]`.

## Spec Gaps Closed in VCVio
- Opened `tempoxyz/VCVio#7` adding:
  - `LatticeCrypto/MLDSA/Concrete/PureSpec.lean` (`pkDecodeChecked`, pure-Lean `pureShakePrimitives` over `VCVio.Algorithms.Keccak`, and `mldsaVerifyInternalBytes`).
  - `HashSig/SLHDSA/Concrete/VerifyBytes.lean` (`slhVerifyInternalBytes` & `slhVerifyPureBytes`).
