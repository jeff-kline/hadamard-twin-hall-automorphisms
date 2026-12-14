# R-03 report (Claude Sonnet 5.5 prover lane)

Task: prove `border_not_marked` and `finite_marked` (BRIEF "Cases" 1-6).

## Result
Both pinned declarations are proved (bodies are now one-line wrappers around
`border_not_marked_aux` / `finite_marked_aux`; statements unchanged, `sorry` bodies only).
CI axioms for both: [propext, Classical.choice, Quot.sound]. Only `recognition` still uses `sorryAx`
(not started, R-04).

## CI runs (this round)
| # | run id | outcome | duration |
|---|--------|---------|----------|
| 1 | 49197311358 | failure: heartbeat timeout in `Bounds.lean` `abs_SF_le`/`abs_SS_le` (only errors; later files not reached) | ~4m13s |
| 2 | 49197860578 | failure: same two declarations (explicit-argument patch insufficient) | ~4m35s |
| 3 | 49198438315 | success: whole library builds, audit axioms standard | ~4m36s |

R-03: 3 runs, ~13.4 min. Cumulative: 8 runs, ~36 min (cap 25 / 150). Adding this report triggers a
further push run (run 4 of R-03, 9 cumulative), which is a docs-only change.
Fix for 1-2: generic lemmas `abs_sumprod_snd` / `abs_sumprod_fst` over an arbitrary finset `T`, then
`abs_SF_le`/`abs_SS_le` by term (the filtered product was what blew up unification).

## New files (lean/TwinHad/)
OddSet (odd-size-fibre machinery, strip bounds), Bounds (decomposition S = 1 + FA*FC + Sfst + Ssnd + Scor
and crude bounds), CasePairs (crude_I/crude_X, explicit_pairs, corner4a, case4a, case4b),
Case5 (tournament4, case5), Case3 (pair_strip, three_core, strips_three), Exclude (bound4, bound3,
border_not_marked_aux, finite_marked_aux). Wired into TwinHad.lean, Statements.lean (import Exclude),
TwinHadAudit.lean.

## Case lemma statements
- `bound3 (hs : 14 ≤ s) (hp : IsTwinPair s A C) R Rf (hRf : Rf = eraseNone R) (hcard : Rf.card = 3) :
  |rowProdSum (twinH A C) R| < s^2 - 4s` (border row + three finite rows).
- `bound4 ... (hcard : Rf.card = 4) (h1 : |image fst| ≠ 1) (h2 : |image snd| ≠ 1)
  (h3 : ¬(|image fst| = 2 ∧ |image snd| = 2)) : |rowProdSum (twinH A C) R| < s^2 - 4s`.
- `case4a`, `case4b`, `case5`: the (2,4), (4,2), (4,4) image-size cases of bound4 (s = 14 refined
  via corner cancellation / tournament4 where the unrefined bound is too weak).
- `border_not_marked_aux`, `finite_marked_aux`: the two pinned statements.

## Remains
`recognition` (R-04); `lean/ALLOW_SORRY` must stay until then. No `native_decide`, no axioms added.
Warnings only: deprecated `if_pos`/`if_neg`/`push_neg` (cosmetic).
