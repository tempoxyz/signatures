# Upstream

Code written to be copied into [VCVio](https://github.com/Verified-zkEVM/VCVio) as it is, built
here against the pinned commit (`../../vcvio.rev`).

- **Imports:** only `Mathlib`, `VCVio` and `Upstream` modules; nothing of `Spec`, `Slhdsa`, `Link`,
  `Reduction` or Aeneas.
- **Conventions:** VCVio's.
  - Lean modules (`module`, `public import`, `@[expose]`).
  - A copyright header and a module docstring in every file, files under 1500 lines.
  - No heartbeat or `synthInstance` options.
  - Handlers built with `where toFun` are tagged `@[simps]`; sums of handlers are used through `add_apply` lemmas.
  - Each main theorem's docstring states its model, key count and query budgets.

`../scripts/check-upstream.sh` (step 0d of `../scripts/check.sh`) enforces the import rule and the
file conventions, and checks that `../Upstream.lean` imports every module. Steps 2, 3, 5 and 6 of
`check.sh` cover this library as they cover the others.

| File | Contents |
| --- | --- |
| `SignatureAlg/SigningOracle.lean` | `runWithSigningOracle` lemmas: `pure`, `bind`, `map`, lifted computations, ambient and signing queries, `mem_support_sign_of_mem_log` |
| `SignatureAlg/Guarded.lean` | a scheme behind a partial injective message encoding; SUF-CMA transfer under every stateful oracle interpretation and in the ROM, `romQueryBound_reduceS` |
| `SignatureAlg/Buff.lean` | the BUFF games of Cremers et al.: message binding (MBS), conservative and destructive exclusive ownership (S-CEO, S-DEO); `rom_evalDist_true_le` |
| `SignatureAlg/GuardedBuff.lean` | MBS, S-CEO and S-DEO transfer through `Guarded.scheme`, under every stateful oracle interpretation and in the ROM |
| `SignatureAlg/Coded.lean` | a scheme seen through encodings of keys and signatures (`View`); the same transfers and query budgets |
| `MultiUser/Basic.lean` | the `n`-user scheme `muAlg`, the reduction for user `i`, the guessing bound `mu_suf_le_sum`, `reduce_queryBound` |
| `MultiUser/Corrupt.lean` | the game with adaptive corruptions, `reduceC`, the identical-until-corruption step, `mu_corr_suf_le_sum`, `reduceC_queryBound` |
