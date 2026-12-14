# R-04 report (Claude Sonnet 5.5 prover lane)

Task: prove `recognition`, add `equiv_iff`, delete `lean/ALLOW_SORRY`, strict CI.

## Result
`recognition` and the new pinned corollary `equiv_iff` (Theorems.lean) are proved. No `sorry` remains
anywhere; `lean/ALLOW_SORRY` was deleted in the first push of the round, so both runs were strict
checks. `recognition` is a one-line wrapper around `recognition_aux` (new file `Recover.lean`);
`equiv_iff` follows from `recognition` (forward) and `tripleEquiv` (backward). Statement of `recognition`
unchanged.

## CI runs
| # | run id | outcome | duration |
|---|--------|---------|----------|
| 1 | 49199770574 | failure: `Equiv.removeNone_some` needs explicit `e`; `eps_exists` lacked `14 ≤ s` for `1 < card I` | ~5m11s |
| 2 | 49200386098 | success, strict release check | ~4m36s |

R-04: 2 runs, ~9.8 min. Cumulative: 11 runs, ~46 min (caps 25 / 150), counting R-03's report push as one run.

## Strict-check run: 49200386098
Step "Check for placeholders and extra axioms": "No placeholders found; every audited declaration uses
only the standard axioms."
- `'TwinHad.recognition' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'TwinHad.equiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Structure of Recover.lean
`rect`, `rect_marked`, `marked_unique` (a marked quadruple through two non-adjacent rows is that
rectangle), `adj_two_marked` (adjacent rows lie in two marked quadruples), `recover_rows` (border fixed,
`σ` is `some (f i, g x)` via `Equiv.removeNone` and `rook_product_form`), `transposeEquiv` (columns via
`twinH_transpose`), sign lemmas, `core_sum_snd`/`core_sum_fst` (`f' = f`, `g' = g`), `eps_exists`,
`recognition_aux`. Also `IsTwinFactor.neg`, `IsTwinPair.neg_left`.

## Line count
`wc -l lean/TwinHad/*.lean lean/*.lean`: 2986 total.

## Notes
Deprecation warnings (`if_pos`, `if_neg`, `push_neg`) left as is.
