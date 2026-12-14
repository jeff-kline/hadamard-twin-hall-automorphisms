# R-02 report (Lean prover lane, Claude Sonnet 5.5)

## CI runs (3 of 5 allowed this round)

| Run ID | Commit | Content | Duration | Outcome |
|---|---|---|---|---|
| 49191784103 | 9511e65 | proofs of the easy pinned lemmas; new `Pair`, `Factor`, `Columns`, `Rook`, `RectAux` files; instance fields; a diagnostic file `InstanceProbe.lean` | 3m52s | failure, only in `InstanceProbe.lean` (intended diagnostic); every other module built |
| 49192797152 | d18961a | `Hadamard.lean` added, `rect_value`/`rook_product_form`/`twinH_hadamard` wired, probe removed | 5m17s | failure: one parse error in `Hadamard.lean` (missing `open Matrix` for the `ᵀ` notation) |
| 49193413009 | 127b970 | `open Matrix` added | 5m13s | success, 0 errors |

Cumulative: 5 runs, about 22.6 CI minutes (R-01: 2 runs, 8m12s; R-02: 3 runs, 14m22s) of the 25 runs / 150 minutes caps. `ALLOW_SORRY` is still present. The audit of run 49193413009 shows `[propext, Classical.choice, Quot.sound]` (no `sorryAx`) for every audited declaration except the three below. (`SignedEquiv.symm` and `paley17_symm` show `[propext, Quot.sound]`.)

## Proved (axiom-clean in the audit)

`IsTwinFactor.mul_transpose`, `twinH_hadamard`, `twinH_neg_neg`, `twinH_transpose`, `recognition_converse`, `tripleEquiv` (def), `SignedEquiv.symm` (def, `eq` field proved), `rowProdSum_equiv`, `rect_value`, `rook_product_form`, `paley17_twinFactor`, `paley19_twinFactor`, `instance_s18`, plus all helper lemmas below. No `first | ... | sorry` fallbacks remain.

## Still `sorry`

- `border_not_marked`, `finite_marked` (`Statements.lean`) and `recognition` (`Theorems.lean`): R-03, as instructed. The tools for the first two are in `Factor.lean` and `Columns.lean`.

## Mechanism notes

- The pinned statements are unchanged; `rect_value`, `rook_product_form` and `twinH_hadamard` are now one-line wrappers over `rect_value_aux` (`RectAux.lean`), `rook_product_form_aux` (`Rook.lean`) and `twinH_hadamard_aux` (`Hadamard.lean`); this kept the heavy proofs in files that do not depend on `Statements`.
- `twinH_hadamard` route: `core A C (i,x) (k,z) = 1*oh x z + oh i k*(-1) + oh i k*oh x z + A i k*C x z` (`core_eq_sum`, using zero diagonals), then the double sum of a product of two such 4-term expressions is expanded into 16 products of an `I`-sum and an `X`-sum (`dd`), each evaluated by the `s_*` lemmas; the final identity closes with `linear_combination hp.flip i j x y` (the flip of `A_ji C_yx` against `A_ij C_xy`). Row sum of the core is `-1` (`core_rowsum`).
- `rect_value` route: `rowProdSum_twinH` (border column = 1), `sum_split4` with `U = {i,j}`, `W = {x,y}`; region `(q-2)(r-2)`, the four strips `-1` each (via `sum_compl_pair_gram`), corners `0` (via `IsTwinPair.corner_zero`).
- `rook_product_form`: route of BRIEF Recovery step 3, with `rook_clique_fst` (a family of more than `|I'|` pairwise-sharing points lies on one first-line), bijectivity from `Fintype.bijective_iff_injective_and_card`.

## Diagnosis of the R-01 `decide +kernel` failures (item 2)

Run 49191784103 shows the error: `failed to synthesize Decidable (∀ (i j : Fin 17), i ≠ j → paley 17 i j = 1 ∨ paley 17 i j = -1)` and the same for `∀ i j : Fin 17, paley 17 j i = paley 17 i j`. So `decide`/`decide +kernel` cannot even form the instance for these two statements; it is an instance-synthesis failure, not kernel cost or a false statement. (I did not find out why these two shapes fail while `diag`, `rowsum`, `gram`, `skew` synthesise; unresolved.) Replaced by proofs: `paley_offdiag` (generic, by unfolding), and `paley17_symm` (uses `-1 = 4*4` in `Fin 17`: `∀ y, (4*y)*(4*y) = -(y*y)` and `∀ i j, -(j-i) = i-j` by `decide`, then an `iff` of the existence conditions). `symm` for `paley 19` is vacuous (`19 % 4 = 3`).

## Helper lemmas (statements; files under `lean/TwinHad/`)

### `Pair.lean`
- `IsTwinPair.mod_cases : (card I % 4 = 3 ∧ card X % 4 = 1) ∨ (card I % 4 = 1 ∧ card X % 4 = 3)`
- `IsTwinPair.flip (hp) (i j x y) : A j i * C y x = -(A i j * C x y)`
- `IsTwinPair.corner_zero (hp) (i j x y) : (A j i + A i j) * (C y x + C x y) = 0`

### `Factor.lean` (generic; `M : Matrix ι ι ℤ`, `h : IsTwinFactor M`)
- `prod_pm_one T f (hf : ∀ t ∈ T, f t = 1 ∨ f t = -1) : ∏ t ∈ T, f t = 1 ∨ ∏ t ∈ T, f t = -1`
- `abs_mul_le_one_of : |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1`
- (L0) `abs_sum_compl_le f W : |∑ z ∈ Wᶜ, f z| ≤ |∑ z, f z| + ∑ z ∈ W, |f z|`
- (L0, bounded) `abs_sum_compl_le_card f (hf : ∀ z, |f z| ≤ 1) W : |∑ z ∈ Wᶜ, f z| ≤ card ι - W.card`
- `abs_sum_le_of_zero g (hg : ∀ z, |g z| ≤ 1) W Z (hZ : Z ⊆ W) (hz : ∀ z ∈ Z, g z = 0) : |∑ z ∈ W, g z| ≤ W.card - Z.card`
- `IsTwinFactor.abs_le_one h i j : |M i j| ≤ 1`
- (L3) `IsTwinFactor.mul_self_offdiag h (hij : i ≠ j) : M i j * M i j = 1`
- (L1) `IsTwinFactor.abs_sum_compl_row h (hx : x ∈ W) : |∑ z ∈ Wᶜ, M x z| ≤ W.card - 1`
- (L2) `IsTwinFactor.abs_sum_compl_gram h (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) : |∑ z ∈ Wᶜ, M x z * M y z| ≤ W.card - 1`
- `IsTwinFactor.sum_compl_pair_gram h (hxy : x ≠ y) : ∑ z ∈ {x, y}ᶜ, M x z * M y z = -1` (exact value)
- `sign_core`, `sign_lemma S g (hg : ∀ z ∈ S, g z = 1 ∨ g z = -1) : ∃ e : ℕ, |∑ z ∈ S, g z| = S.card - 2 e ∧ ∀ h, (∀ z ∈ S, |h z| ≤ 1) → |∑ z ∈ S, h z * g z| ≤ |∑ z ∈ S, h z| + 2 e`
- (L4) `IsTwinFactor.four_row h (T : Finset ι) : ∃ e : ℕ, |∑ z ∈ Tᶜ, ∏ t ∈ T, M t z| = card ι - T.card - 2 e ∧ ∀ t₀ ∈ T, |∑ z ∈ Tᶜ, ∏ t ∈ T.erase t₀, M t z| ≤ |∑ z ∈ T.erase t₀, M t₀ z| + 2 e` (here `e` is the minority count of `∏_{t∈T} M t z` on `Tᶜ`; `T` arbitrary, in particular four rows).

### `Columns.lean`
Throughout `Rf : Finset (I × X)` are the finite rows, `U = Rf.image Prod.fst`, `W = Rf.image Prod.snd`.
- `sum_split4 U W F : ∑ p : I × X, F p.1 p.2 = ∑ k ∈ Uᶜ, ∑ z ∈ Wᶜ, F k z + ∑ k ∈ U, ∑ z ∈ Wᶜ, F k z + ∑ k ∈ Uᶜ, ∑ z ∈ W, F k z + ∑ k ∈ U, ∑ z ∈ W, F k z`
- `core_sameX`, `core_sameI`, `core_off` (and pair forms `core_sameX'`, `core_sameI'`, `core_off'`): `x = y → core (i,x) (j,y) = 1`; `x ≠ y → i = j → ... = -1`; `x ≠ y → i ≠ j → ... = A i j * C x y`.
- `abs_core_le_one hA hC p q : |core A C p q| ≤ 1`; `abs_prod_core_le_one hA hC Rf p : |∏ a ∈ Rf, core A C a p| ≤ 1`.
- `rowProdSum_twinH A C R : rowProdSum (twinH A C) R = 1 + ∑ p : I × X, ∏ a ∈ Finset.eraseNone R, core A C a p` (border column contributes `1`; border row contributes factor `1`).
- `rowProdSum_decomp A C R Rf (hRf : Rf = Finset.eraseNone R) : rowProdSum (twinH A C) R = 1 + (region) + (strips k ∈ U, z ∉ W) + (strips k ∉ U, z ∈ W) + (corners)`, each term `∑ k ∈ _, ∑ z ∈ _, ∏ a ∈ Rf, core A C a (k, z)`.
- Region: `prod_core_region Rf (hk : k ∉ U) (hz : z ∉ W) : ∏ a ∈ Rf, core A C a (k, z) = (∏ a ∈ Rf, A a.1 k) * ∏ a ∈ Rf, C a.2 z`; `region_sum Rf : (region double sum) = (∑ k ∈ Uᶜ, ∏ a ∈ Rf, A a.1 k) * ∑ z ∈ Wᶜ, ∏ a ∈ Rf, C a.2 z`.
- Strip at first index `k` (`z ∉ W`): `prod_core_strip_fst Rf k (hz : z ∉ W) : ∏ a ∈ Rf, core A C a (k, z) = (-1) ^ #{a ∈ Rf | a.1 = k} * ((∏ a ∈ Rf.filter (¬ a.1 = k), A a.1 k) * ∏ a ∈ Rf.filter (¬ a.1 = k), C a.2 z)`; `abs_strip_fst hA Rf k : |∑ z ∈ Wᶜ, ∏ a ∈ Rf, core A C a (k, z)| = |∑ z ∈ Wᶜ, ∏ a ∈ Rf.filter (¬ a.1 = k), C a.2 z|`.
- Strip at second index `z` (`k ∉ U`): `prod_core_strip_snd Rf (hk : k ∉ U) z : ∏ a ∈ Rf, core A C a (k, z) = (∏ a ∈ Rf.filter (¬ a.2 = z), A a.1 k) * ∏ a ∈ Rf.filter (¬ a.2 = z), C a.2 z`; `abs_strip_snd hC Rf z : |∑ k ∈ Uᶜ, ∏ a ∈ Rf, core A C a (k, z)| = |∑ k ∈ Uᶜ, ∏ a ∈ Rf.filter (¬ a.2 = z), A a.1 k|`.
- Corners: `abs_corner_le hA hC Rf U W : |∑ k ∈ U, ∑ z ∈ W, ∏ a ∈ Rf, core A C a (k, z)| ≤ U.card * W.card`.

### `Rook.lean`, `RectAux.lean`, `Hadamard.lean`
- `rookAdj_def`, `rook_clique_fst`, `rook_product_form_aux` (statement = pinned 10).
- `rect_value_aux` (statement = pinned 7).
- `d1`, `dd`, `oh`, `s_*` sum lemmas, `s_M_M`, `core_eq_sum`, `core_rowsum`, `core_gram hp i x j y : ∑ q, core A C (i,x) q * core A C (j,y) q = s^2 * ((if i = j then 1 else 0) * (if x = y then 1 else 0)) - 1`, `twinH_hadamard_aux` (statement = pinned 2).

## Notes for R-03

- Within `finite_marked`/`border_not_marked`, use `rowProdSum_decomp` with `Rf := Finset.eraseNone R` (for `none ∈ R` the border row is dropped automatically, `Rf` has 3 rows) and the strip/region/corner lemmas; `four_row` gives the exact `e`-dependence for the four-distinct-index case.
- Mirror finding from R-01 stands: lines can be marked at `s = 14`, so `finite_marked` must keep the line disjuncts.
- Deprecation warnings only (`if_pos`/`if_neg` suggest `ite_eq_left`/`ite_eq_right`, `push_neg` suggests `push Not`); harmless.
