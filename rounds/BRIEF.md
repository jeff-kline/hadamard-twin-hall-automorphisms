# Lean formalization brief: twin Hadamard matrices determine their factors (s ≥ 14)

Paper: `paper/main.tex` on this branch (same text as `main` at 0c6113c), Section 1.1 (definitions, Theorem 1) and Section 2 (proof). Read Sections 1.1 and 2 in full before writing anything. This brief restates the proof in a Lean-friendly form; where it differs in arrangement from the paper, the mathematics is the same.

## Binding constraints

- Work only in this worktree (`/Users/klinellc/Documents/hm-ai/hadamard-twin-hall-automorphisms-lean`, branch `lean`). Never touch `main`, the release checkout, or any other repository. Commit with the repository-local identity (already set: Jeff Kline, noreply). End commit messages with `Co-Authored-By: Claude Sonnet 5.5 <noreply@anthropic.com>`.
- No local Lean. Every compile is a push to `origin lean`, which runs `.github/workflows/lean.yml` (about 4 min setup). Each push is a paid experiment: batch work, read the whole log, fix every error before the next push. Wait for your own run with `gh run watch <id> --exit-status` as a tracked background job and read its log (`gh run view <id> --log`) before reporting. Hand back only with the CI outcome.
- Check Mathlib names against the pinned source tree `/private/tmp/claude-501/s/979985367267/scratchpad/mathlib4` (v4.36.0, read-only; use `rg`). If it is gone, use `gh api` at tag v4.36.0.
- Python only through `~/.venvs/claude/bin/python -I script.py` (script files, never stdin heredocs, never system python), `nice -n 19`, at most 1 CPU-minute per check.
- No `sorry`/`admit` left in proved declarations at the end of a proof round; never `native_decide`, never `axiom`. `decide +kernel` on small concrete instances is fine.
- Stall rule: if the same declaration fails in three consecutive runs, stop pushing it, leave it `sorry`, and report the error and your diagnosis.
- Caps: whole formalization at most 25 CI runs and 150 CI minutes; per round as stated below.
- Put the main theorems in `lean/TwinHad/Theorems.lean` (last file; imports everything). Put a shared `lean/TwinHad/Prelude.lean` with `import Mathlib` (or `Mathlib.Tactic` plus what you need) imported by every file. `lean/TwinHad.lean` imports all modules. `lean/TwinHadAudit.lean` has one fully qualified `#print axioms TwinHad.<name>` per pinned declaration.
- Pinned declarations (the statements file and `Theorems.lean`) must not change after the statements round is accepted, except replacing `sorry` bodies. If one turns out false or unprovable as stated, stop and report; do not weaken it yourself.

## Scope (approved)

| Item | Paper | In |
|---|---|---|
| Definitions: twin factor, `twinH A C` (bordered, rows/cols `Option (I × X)`), signed equivalence | §1.1 | yes |
| `twinH A C` is Hadamard: `H * Hᵀ = s² • 1` | §1.1 | yes |
| `twinH (-A) (-C) = twinH A C`; `(twinH A C)ᵀ = twinH (-A) C` | §1.1, §2.3 | yes |
| Converse of Theorem 1: a triple `(f, g, ε)` gives a signed equivalence | Thm 1 | yes |
| Four-row invariant `S` and its behaviour under signed equivalence | §2.1 | yes |
| Rectangle value `S = s² - 4s` | §2.1 | yes |
| Exclusion of all other quadruples for `s ≥ 14`, including the two `s = 14` refinements | §2.2 | yes |
| Recovery: border fixed, product form, common sign, `f' = f`, `g' = g`, `ε` | §2.3 | yes |
| Theorem 1 for even `s ≥ 14` (assembly) | Thm 1 | yes |
| Equivalence criterion after Theorem 1 (`H(A,C) ~ H(A',C')` iff `(A',C') ≅ (A,C)` or `(-A,-C)`) | after Thm 1 | optional, last |
| Non-vacuity: an explicit twin pair with `s ≥ 14` satisfying all hypotheses | — | yes |
| Theorem 1 for `s = 6, 8, 10, 12` (computation), order-784 count, Theorems 2, 3, 10, 11, Corollaries 12, 13 | §2.4–§8 | no |

## Definitions (suggested shapes; keep them this simple)

```lean
namespace TwinHad
open Finset Matrix

/-- Twin factor of order `card ι` (paper §1.1). -/
structure IsTwinFactor {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : Prop where
  odd : Odd (Fintype.card ι)
  diag : ∀ i, M i i = 0
  offdiag : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1
  rowsum : ∀ i, ∑ j, M i j = 0
  gram : ∀ i j, i ≠ j → ∑ k, M i k * M j k = -1
  symm : Fintype.card ι % 4 = 1 → ∀ i j, M j i = M i j
  skew : Fintype.card ι % 4 = 3 → ∀ i j, M j i = -M i j
```
(`MMᵀ = mI - J` is `gram` off the diagonal; on the diagonal it follows from `diag` and `offdiag`. Prove the matrix form as a lemma `IsTwinFactor.mul_transpose` so the fidelity auditor can compare.)

```lean
/-- Core entries (paper's entry rule). Rows/cols `I × X`. -/
def core (A : Matrix I I ℤ) (C : Matrix X X ℤ) : Matrix (I × X) (I × X) ℤ :=
  fun p q => if p.2 = q.2 then 1 else if p.1 = q.1 then -1 else A p.1 q.1 * C p.2 q.2

/-- The bordered twin Hadamard matrix; `none` is the border. -/
def twinH (A : Matrix I I ℤ) (C : Matrix X X ℤ) : Matrix (Option (I × X)) (Option (I × X)) ℤ
  | some p, some q => core A C p q
  | _, _ => 1

/-- Signed equivalence `PHQᵀ = H'`: rows `a ↦ σ a` with sign `rs a`, columns `b ↦ τ b` with sign `cs b`. -/
structure SignedEquiv {α β : Type*} (H : Matrix α α ℤ) (H' : Matrix β β ℤ) where
  σ : α ≃ β
  τ : α ≃ β
  rs : α → ℤ
  cs : α → ℤ
  rs_sign : ∀ a, rs a = 1 ∨ rs a = -1
  cs_sign : ∀ b, cs b = 1 ∨ cs b = -1
  eq : ∀ a b, H' (σ a) (τ b) = rs a * cs b * H a b

/-- Four-row sum `S` (any finset of rows). -/
def rowProdSum (H : Matrix α α ℤ) (R : Finset α) : ℤ := ∑ b, ∏ a ∈ R, H a b
```

Standing hypotheses for a twin pair at `s`: `Even s`, `card I = s - 1`, `card X = s + 1`, `IsTwinFactor A`, `IsTwinFactor C` (and the same for the primed pair). For `s ≥ 4` even, exactly one of `s-1`, `s+1` is `≡ 3 mod 4`, so exactly one factor is skew; prove `oneSkew : (∀ i j, A j i = A i j ∧ ...)`-style facts once and reuse.

## Pinned statements (R-01 writes these with `sorry`)

Names are suggestions; keep a list in the report.

1. `IsTwinFactor.mul_transpose` : `M * Mᵀ = (card ι : ℤ) • 1 - Matrix.of (fun _ _ => 1)`.
2. `twinH_hadamard` : `twinH A C * (twinH A C)ᵀ = ((s : ℤ)^2) • 1` (twin-pair hypotheses, `4 ≤ s`).
3. `twinH_neg_neg` : `twinH (-A) (-C) = twinH A C` (no hypotheses needed).
4. `twinH_transpose` : `(twinH A C)ᵀ = twinH (-A) C` (twin-pair hypotheses).
5. `tripleEquiv` and `recognition_converse` : for `f : I ≃ I'`, `g : X ≃ X'`, `ε = ±1` with `∀ i j, A' (f i) (f j) = ε * A i j` and `∀ x y, C' (g x) (g y) = ε * C x y`, the map `Equiv.optionCongr (Equiv.prodCongr f g)` on rows and columns with all signs `1` is a `SignedEquiv (twinH A C) (twinH A' C')`. (State as: `∀ a b, twinH A' C' (T a) (T b) = twinH A C a b`.)
6. `SignedEquiv.symm` (the inverse equivalence: `σ.symm`, `τ.symm`, signs `rs ∘ σ.symm`, `cs ∘ τ.symm`) and `rowProdSum_equiv` : for `E : SignedEquiv H H'` and `R` with `R.card = 4`, `rowProdSum H' (R.map E.σ.toEmbedding) = (∏ a ∈ R, E.rs a) * rowProdSum H R`.
7. `rect_value` : `i ≠ j`, `x ≠ y` → `rowProdSum (twinH A C) {some (i,x), some (i,y), some (j,x), some (j,y)} = (s:ℤ)^2 - 4*s` (twin-pair hypotheses, `4 ≤ s`).
8. `border_not_marked` : `14 ≤ s`, `R.card = 4`, `none ∈ R` → `|rowProdSum (twinH A C) R| ≠ (s:ℤ)^2 - 4*s`.
9. `finite_marked` : `14 ≤ s`, `R.card = 4`, `none ∉ R`, `|rowProdSum (twinH A C) R| = (s:ℤ)^2 - 4*s` → `R` is a rectangle (`∃ i j x y, i ≠ j ∧ x ≠ y ∧ R = {some (i,x), some (i,y), some (j,x), some (j,y)}`) or lies on a line (`∃ i, ∀ a ∈ R, ∃ x, a = some (i,x)` or `∃ x, ∀ a ∈ R, ∃ i, a = some (i,x)`).
10. `rook_product_form` (pure combinatorics): `σ : I × X ≃ I' × X'`, `card I = card I' = q`, `card X = card X' = r`, `2 ≤ q < r`, and `σ` preserves the relation `adj p p' := p ≠ p' ∧ (p.1 = p'.1 ∨ p.2 = p'.2)` in the forward direction (`adj p p' → adj (σ p) (σ p')`; the route below needs only this) → `∃ f : I ≃ I', ∃ g : X ≃ X', ∀ p, σ p = (f p.1, g p.2)`.
11. `recognition` (in `Theorems.lean`) : Theorem 1 for `Even s`, `14 ≤ s`, two twin pairs at `s`, `E : SignedEquiv (twinH A C) (twinH A' C')`. Conclusion:
    `E.σ none = none ∧ E.τ none = none ∧ ∃ (f : I ≃ I') (g : X ≃ X') (ε c : ℤ), (ε = 1 ∨ ε = -1) ∧ (c = 1 ∨ c = -1) ∧ (∀ i x, E.σ (some (i,x)) = some (f i, g x)) ∧ (∀ i x, E.τ (some (i,x)) = some (f i, g x)) ∧ (∀ a, E.rs a = c) ∧ (∀ b, E.cs b = c) ∧ (∀ i j, A' (f i) (f j) = ε * A i j) ∧ (∀ x y, C' (g x) (g y) = ε * C x y)`.
12. `instance_s14` (or the smallest `s ≥ 14` that `decide +kernel` handles): explicit `A`, `C` with `IsTwinFactor` proved, so the hypotheses of `recognition` are satisfiable. Candidate: Paley conference graph on `ZMod 13` (or `Fin 13`) and a doubly regular tournament on 15 points (a construction is in `/private/tmp/claude-501/s/477023887167/scratchpad/cold-recog/build.py`; read it, do not run it as is), or Paley on 17 and 19 (`s = 18`). Put it in its own file and build target so a slow `decide` cannot sink the other files; probe the smallest instance first.

Test each statement mentally at degenerate values before pushing (empty `R`, `q = 1`, equal indices) and add only hypotheses the paper has.

## Proof route (for R-02 onward)

Notation: `q = s-1 = card I`, `r = s+1 = card X`. For a finite row `ρ = (i,x)` and column `(k,z)`, `e_ρ(k,z) = core A C (i,x) (k,z)`. All border entries are 1, so for `R` containing `none`, `rowProdSum R = rowProdSum (R.erase none)` restricted… more precisely `S(R) = 1 + Σ_{(k,z)} Π_{ρ ∈ R finite} e_ρ(k,z)`: the border column contributes 1 and the border row contributes factor 1.

### Generic factor lemmas (one file, used everywhere)
For a twin factor `M` on `ι`, a finset `W ⊆ ι`, and `z ∉ W`:
- (L0) `|Σ_{z ∉ W} f z| ≤ |Σ_z f z| + Σ_{z ∈ W} |f z|`, and `|Σ_{z∉W} f z| ≤ card ι - card W` when `|f| ≤ 1`.
- (L1) `x ∈ W` → `|Σ_{z ∉ W} M x z| ≤ card W - 1` (row sum 0, `M x x = 0`).
- (L2) `x ≠ y`, both in `W` → `|Σ_{z ∉ W} M x z * M y z| ≤ card W - 1` (gram `-1`, two diagonal zeros).
- (L3) For `z ∉ W` and `x ∈ W`: `M x z * M x z = 1`. Hence a product over a list of row indices in `W` equals the product over the indices of odd multiplicity.
- (L4, four rows) For distinct `x₁..x₄ ∈ W` (`card W = 4`), let `π z = Π_t M x_t z` on `z ∉ W`, `P = #{π = 1}`, `N = #{π = -1}`, `e = min P N`. Then `|Σ_{z∉W} π z| = (card ι - 4) - 2e` and, for each `t`, `|Σ_{z∉W} Π_{t' ≠ t} M x_{t'} z| ≤ |Σ_{z ∈ W, z ≠ x_t} M x_t z| + 2e` (the triple product is `M x_t z · π z`; split by majority/minority sign; then use row sum 0).

### Column decomposition
For finite rows `R` with `U = R.image (·.1)`, `W = R.image (·.2)`:
`Σ_{(k,z)} Π e = Σ_{k∉U, z∉W} + Σ_{k∈U, z∉W} + Σ_{k∉U, z∈W} + Σ_{k∈U, z∈W}`.
- Region `k∉U, z∉W`: every `e_ρ(k,z) = A ρ.1 k * C ρ.2 z`, so the sum factors as `F_A · F_C` with `F_A = Σ_{k∉U} Π_ρ A ρ.1 k`, `F_C = Σ_{z∉W} Π_ρ C ρ.2 z`.
- Strip `k ∈ U`, `z ∉ W`: `Π_ρ e_ρ(k,z) = (-1)^{#{ρ : ρ.1 = k}} · Π_{ρ.1 ≠ k} A ρ.1 k · Π_{ρ.1 ≠ k} C ρ.2 z`, so `|strip_k| = |Σ_{z∉W} Π_{ρ.1 ≠ k} C ρ.2 z|`.
- Strip `z ∈ W`, `k ∉ U`: `Π_ρ e_ρ(k,z) = Π_{ρ.2 ≠ z} A ρ.1 k · C ρ.2 z` (rows with `ρ.2 = z` give 1), so `|strip_z| = |Σ_{k∉U} Π_{ρ.2 ≠ z} A ρ.1 k|`.
- Corners: every entry is `±1`, so `|corner sum| ≤ card U · card W`.

### Cases (four finite rows; then border + three finite rows)
Classify each coordinate's multiplicity pattern. Odd-set `O` = indices of odd multiplicity.
1. **Line**: one coordinate constant. Allowed conclusion of `finite_marked`.
2. **Unbalanced**: some coordinate has pattern `3+1` or `2+1+1` (equivalently `card O = 2`). By (L3) that coordinate's region factor is a two-row product with `card W ≤ 3` omitted, so `|F| ≤ 2` by (L2); the other `|F| ≤ s+1`. Strips and corners together cover at most `card U · r + card W · q ≤ 7(s+1)` columns (one coordinate has ≤ 3 used indices, the other ≤ 4; bound `q, r ≤ s+1`), each contributing at most 1. Border column 1. Total `≤ 1 + 9(s+1) < s² - 4s` for `s ≥ 14`.
3. **Rectangle**: both patterns `2+2`; distinctness forces `R = {i,j} × {x,y}`. Allowed.
4. **Two pairs / four distinct** (`2+2` on one side, `1+1+1+1` on the other). Let the paired side have order `m`, the distinct side `n`. Region: paired factor is exactly `m - 2` (empty odd set, (L3)), distinct factor `≤ n - 4` (L0). Two strips at paired indices: each such strip keeps the 2 rows not at that index, which have distinct other coordinates, so `≤ card W - 1 = 3` by (L2). Four strips at distinct-side indices: keep 3 rows whose paired coordinates have odd set of size 1, so `≤ 2 - 1 = 1` by (L1). Corners `≤ 8`, border 1. Total `≤ (m-2)(n-4) + 19`: for `m = r` this is `s² - 6s + 24`; for `m = q` it is `s² - 6s + 28`, below `s² - 4s` unless `s = 14`. **Refinement at `s = 14`, `m = q`:** rows `(i,x₁),(i,x₂),(j,x₃),(j,x₄)`; the corner entries at `(j,x₁)` and `(j,x₂)` are `A i j · C x₂ x₁` and `A i j · C x₁ x₂`, which cancel because `C` (order 15 ≡ 3 mod 4) is skew. So corners `≤ 6` and `|S| ≤ 138 < 140`. (Prove the bound with the corner sum split as these two plus six others.)
5. **Four distinct on both sides**: `u = q - 4`, `v = r - 4`, `d, e` from (L4) for `A` and `C`. Region `= (u - 2d)(v - 2e)` in absolute value. Strips at `k ∈ U` (four, triples of `C` rows): `≤ T_C + 2e` each where, summed over the four, `Σ T_C = Σ_t |Σ_{z∈W, z≠x_t} C x_t z|` (row sums of the principal 4×4 submatrix of `C` on `x₁..x₄`), `≤ 12`; likewise strips at `z ∈ W` give `≤ Σ_t T_A + 8d ≤ 12 + 8d`. Corners 16, border 1. So `|S| ≤ (u-2d)(v-2e) + 8d + 8e + 41`. Key inequality (use `nlinarith` with these facts): with `0 ≤ 2d ≤ u`, `0 ≤ 2e ≤ v`, `4de ≤ dv + eu`, so `(u-2d)(v-2e) + 8d + 8e ≤ uv - d(v-8) - e(u-8) ≤ uv` when `u, v ≥ 8`. Hence `|S| ≤ uv + 41 = s² - 8s + 56 < s² - 4s` for `s > 14`. **Refinement at `s = 14`:** `C` is skew (order 15). For a skew `±1` 4×4 block with zero diagonal, `Σ_t |row sum_t| ≤ 10` (each row sum is odd, in {±1, ±3}; four rows of absolute value 3 would make every vertex a source or a sink of a 4-vertex tournament, impossible). Prove it by case analysis on the six upper entries (64 cases; `decide` or `rcases` + `omega`). This gives `|S| ≤ uv + 39 = 138 < 140`.
6. **Border + three finite rows**: if a coordinate has pattern `3` or `2+1` (odd set of size 1), that region factor is a one-row sum with `card W ≤ 2`, so `|F| ≤ 1` by (L1); the rest as in case 2: `|S| ≤ 1 + 1·(s+1)… ≤ 1 + 9(s+1)` comfortably. Otherwise three distinct indices on both sides: pair the strip of `A` at `k = i_t` with the strip of `C` at `z = x_t`. With `u_t = Π_{t' ≠ t} A i_{t'} i_t` and `v_t = Π_{t'≠t} C x_{t'} x_t`, the first strip equals `u_t (1 + v_t)` and the second `-v_t (1 + u_t)` (use gram `-1` with one omitted term), so the pair sums to `u_t - v_t`, `|·| ≤ 2`. Region `≤ (q-3)(r-3)`, corners 9, border 1: `|S| ≤ (s-4)(s-2) + 6 + 9 + 1 = s² - 6s + 24 < s² - 4s`.

All five bounds are polynomial inequalities in `s` once the case data are in place; prove each final comparison with `nlinarith`/`omega` from `14 ≤ s`.

### Recovery (Section 2.3)
1. `rect_value` + `border_not_marked` + `finite_marked` + `rowProdSum_equiv` (|S| invariant; `|∏ rs| = 1`): `E.σ none = none` because every finite row lies in a rectangle (marked) and `none` lies in no marked quadruple, and `σ` maps marked quadruples to marked quadruples (if `σ none = some p'`, take a rectangle `R'` of `H'` containing `p'`; its preimage under `σ` contains `none` and is marked by `rowProdSum_equiv` for `E.symm`, contradicting `border_not_marked`).
2. Joined relation: two distinct finite rows are joined iff at least two marked quadruples contain both. Differing in both coordinates → contained in exactly one marked quadruple (the rectangle; lines are excluded). Sharing a coordinate → in at least `q - 1 ≥ 2` rectangles. So joined ⇔ `adj`. `σ` preserves joined (marked quadruples are preserved), hence `adj`; apply `rook_product_form` to `σ` restricted to finite rows (use `Equiv.optionSubtypeNe` or build `I × X ≃ I' × X'` from `σ` and `σ none = none`).
3. `rook_product_form` route: (a) if a set `K` of pairwise-`adj` points has `card K > q`, all its points share the first coordinate (if two differ in the first coordinate they share the second coordinate `x`; then every other point shares `x`, so `K ⊆ I × {x}`, `card K ≤ q`). (b) The image of a first-line `{i} × X` (size `r > q`) is pairwise adjacent, so it lies in one first-line `{f i} × X'`. `f` is injective (else `2r` points in `r` slots) hence bijective by cardinality. (c) For `x` fixed and `i ≠ j`, `σ(i,x)` and `σ(j,x)` are adjacent but have different first coordinates, so they share the second; define `g x`. Then `σ(i,x) = (f i, g x)`; `g` bijective likewise.
4. Columns: `E` gives a `SignedEquiv (twinH A C)ᵀ (twinH A' C')ᵀ` with roles of `σ, τ` and `rs, cs` swapped; with `twinH_transpose` it is between `twinH (-A) C` and `twinH (-A') C'`, both twin pairs. Steps 1–3 give `E.τ none = none` and `E.τ (some (j,y)) = some (f' j, g' y)`.
5. Signs: `twinH` entries in the border row and column are 1, so `E.eq none b` gives `cs b = rs none` (using `σ none = none`, `H' none _ = 1`, values ±1), `E.eq a none` gives `rs a = cs none`, and `E.eq none none` gives `rs none * cs none = 1`; so all signs equal one `c`.
6. `f' = f`, `g' = g`: for a finite row `(i,x)` and fixed `j`, `Σ_y core A C (i,x) (j,y) = if j = i then 2 - r else 1` (row sums of `C`; `C x x = 0`), and for fixed `y`, `Σ_j core A C (i,x) (j,y) = if y = x then q else -1`. Signs cancel (`c² = 1`), entries are preserved, the column maps are bijective, and `2 - r ≠ 1`, `q ≠ -1`; so `f' j = f i ↔ j = i`, giving `f' = f`, and likewise `g' = g`.
7. `ε`: pick `x₀ ≠ y₀` in `X` and set `ε = C x₀ y₀ * C' (g x₀) (g y₀)`; from `A' (f i) (f j) * C' (g x) (g y) = A i j * C x y` for `i ≠ j`, `x ≠ y` and values `±1` get both identities; diagonals are 0 on both sides.

## Round R-01 (now): setup, definitions and statements only

- Files: `Prelude.lean`, `Defs.lean`, `Statements.lean` (pinned 1–10 with `sorry`), `Instance.lean` (statement 12 with `sorry` or proved if trivial), `Theorems.lean` (11 with `sorry`), `TwinHad.lean`, `TwinHadAudit.lean`. Keep `lean/ALLOW_SORRY` (the CI placeholder check only reports while it exists).
- Before pushing, mirror the definitions in a short Python script (venv, ≤ 1 CPU-minute) at `s = 6` and `s = 10` with Paley inputs (and `s = 14` if you build the order-15 tournament): check `IsTwinFactor`, `twinH` Hadamard, `twinH_neg_neg`, `twinH_transpose`, `rect_value`, and that `rowProdSum` of a few non-rectangle quadruples is below `s² - 4s` at `s = 14`. Save it as `rounds/mirror.py` with its output in the report.
- Caps for R-01: at most 2 CI runs. Push the setup (lakefile, manifest, toolchain, workflow, empty `TwinHad.lean`) together with the statements in one push if you can.
- Report in `rounds/R-01-report.md` (commit it): run IDs, durations, outcome; the full text of `Defs.lean`, `Statements.lean`, `Theorems.lean`; every hypothesis you added beyond this brief and why; any ambiguity in the paper; the mirror output; tokens are recorded by the orchestrator.
- Then stop and hand back. The orchestrator reviews the statements and runs a cold fidelity audit before any proof round.
