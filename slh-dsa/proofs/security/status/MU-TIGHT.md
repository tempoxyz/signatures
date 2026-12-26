# Plan: a tight multi-user SUF-CMA bound

## Goal

For `n` users, bound the multi-user SUF-CMA advantage by the single-user bound's terms, each as one
`n`-instance advantage, instead of `n ×` the single-user bound (`MultiUser.lean`, which guesses
the forged user). The PRF hops are done: `mu_prf_hops` (`MultiUserPrf*.lean`) gives

```
Adv_MU(A) ≤ Pr[g2MU n A] + Adv^{n-PRF}(bMU) + Adv^{n-PRF_msg}(bMsgMU)
```

This plan covers `Pr[g2MU n A]`.

## Shape of the result

```
Pr[g2MU n A] ≤ Adv^ITSR(bItsrMU) + seedColl n
             + Adv^{n-OpenPRE}(bOpenPreMU) + Adv^{n-TCR}(bTcrMU)
             + (w-2)·Adv^{n-UD}(rUdMU) + Adv^{n-PRE}(rPreMU) + Adv^{n-TCR_F}(rTcrMU)
```

- **ITSR stays single-instance.** Its inputs are `(PK.seed, PK.root, M)` and every user's
  signatures are targets of one game. The forgery is a fresh target unless two users share a
  public key. That costs `seedColl n`, the probability that two of `n` draws of `pkSeedDist`
  are equal: `≤ n² / 2 · max_s Pr[pkSeedDist = s]`.
- **Hash terms become `n`-instance problems.** The challenger draws `n` independent public seeds,
  targets are tagged with a user index, and a win on any instance counts. This is the same
  move as `listPrf` for the PRF terms. Each problem gets a sanity lemma `Adv^{n-X} ≤ n · Adv^X`
  (guess the instance and simulate the others), so the `n`-instance assumption is implied by the
  single one (piece 2b). The tight value is that in the ROM/QROM analyses an `n`-instance problem with
  distinct seeds behaves like one instance with `n·T` targets.

## Reuse

The single-user SUF proof (`Suf.lean`) covers every win by four pointwise events of
`(PK.seed, table, forgery, transcript)`: `evItsr`, `evOpen`, `evColl`, `evWots`
(`freshWin_cases`, the same-randomizer case through `evColl_of_coll`). In `g2MU` each event is
evaluated at the forged user's seed, table and own sub-transcript. So the case analysis is
reused unchanged, and each branch only needs a new adversary that serves all `n` users.

## Pieces (one draft PR each, stacked)

| # | branch | content | depends on |
|---|---|---|---|
| 1 | `mu-tight/1-split` | `g2MUW` (game `G2` for `n` users with a win predicate over seeds, tables and output); the per-user transcript projection; `g2MU_le_events`: `Pr[g2MU] ≤ Σ` of the four per-user events. No assumption. Also this plan. | PR #11 |
| 2 | `mu-tight/2-problems` | `n`-instance SM-DT-TCR, OpenPRE, UD, PRE as lifts of the VCVio problems through `thN` (so the VCVio games apply unchanged); `seedColl` and `seedColl_le` | 1 |
| 2b | `mu-tight/2b-hybrid` | sanity lemmas `Adv^{n-X} ≤ n · Adv^X` (guess the instance, simulate the others). Not needed by the bound; it shows the `n`-instance assumption follows from the single one | 2 |
| 3 | `mu-tight/3-itsr` | `bItsrMU`; ITSR branch `≤ Adv^ITSR + seedColl` | 1, 2 |
| 4 | `mu-tight/4-coll` | `bTcrMU`; collision branch `≤ Adv^{n-TCR}`, pointwise from `findCollision_sound` | 2 |
| 5 | `mu-tight/5-open` | `bOpenPreMU`; FORS open-preimage branch, the hidden-leaf embedding per user | 2 |
| 6 | `mu-tight/6-wots` | `n`-instance WOTS game, embedding (`bWotsMU`), the UD hybrid and the final PRE/TCR step | 2 |
| 7 | `mu-tight/7-headline` | composition with `mu_prf_hops`, resource counts, the per-set instances, `REDUCTION_STATUS.md` | 3–6 |

Risk, in order: 6 (the WOTS embedding and hybrid are the largest single-user files), then 5.
Pieces 3 and 4 are small. If 6 stalls, piece 7 can still state the bound with the WOTS branch as
`Pr[g2MUW evWotsMU]`, marked open.

## Status

- [x] PRF hops (`MultiUserPrfHop.lean`, `MultiUserPrfMsgHop.lean`)
- [x] 1 split (`MultiUserSplit.lean`)
- [x] 2 problems (`MultiUserProblems.lean`)
- [ ] 2b hybrid sanity lemmas
- [x] 3 ITSR (`MultiUserItsr.lean`; adds `[Inhabited PkSeed]` for the dummy candidate)
- [x] 4 collision (`MultiUserColl.lean`)
- [x] 5 open preimage (`MultiUserOpen.lean`)
- [x] 6 WOTS
  - [x] 6a steps 8 and 9 over an instance list and caps (`WotsUDOn.lean`, `WotsFinalOn.lean`)
  - [x] 6b multi-user primitives: the `n` users' instances as one instance list, the hash as `thN` (`MultiUserWots.lean`, `wots_mu`)
  - [x] 6c embedding `bWotsMU` of `g2MUW … (atUser evWots)` into the WOTS game (`MultiUserWotsEmbed.lean`, `wots_embed_mu`, `wotsBranch_mu`)
- [x] 7 headline (`MultiUserTight.lean`, `suf_mu_tight`)
- [x] 8 byte level and 128s numbers (`MultiUserBytes.lean`); external pure interface, typed and on byte strings (`MultiUserExternal.lean`, `slhdsa_pure_suf_mu_tight`, `slhdsa_pure_bytes_suf_mu_tight`); per-arity TCR split (`MultiUserTcrSplit.lean`, `suf_mu_tight_split` and its external/byte/128s forms); per-class caps `n · arityTargets vp a` for the split TCR games (`MultiUserClassCaps.lean`, `suf_mu_tight_caps` and its external/byte/128s forms, `tcrArMUT_cap_128s`); the chain SM-TCR(`F`) game at the tight cap `n · #inst · len · (w − 1)` (`MultiUserWotsCaps.lean`, `rTcrMUT` = `rTcrMU` re-typed with equal advantage, `suf_mu_tight_wcaps` and its external/byte/128s forms, `wotsTcrMUT_cap_128s`); quantum forgers: `quantum/Integration/SlhDsaMultiUserTight.lean` (`slhdsa_suf_mu_tight_quantum` and its external/byte forms, OpenPRE term split into DSPR + 3·TCR); open: lazy `bItsrMU` for a concrete ITSR term
- [x] 9 adaptive corruptions, loss `n` (`MultiUserCorrupt.lean`, `mu_corr_suf_le_sum`; `MultiUserCorruptFinal.lean`, `slhdsa_suf_mu_corr`; quantum forgers: `quantum/Integration/SlhDsaMultiUserCorrupt.lean`). Tight with corruptions: not in this model (the PRF and WOTS UD hops cannot answer a corruption)
