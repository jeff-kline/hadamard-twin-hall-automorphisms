# R-01 report (Lean prover lane, Claude Sonnet 5.5)

## CI runs (2 of the 2 allowed)

| Run ID | Commit | Content | Duration | Outcome |
|---|---|---|---|---|
| 49188656539 | e66a8af | all definitions, pinned statements 1-11 and 12 as `sorry` | 3m39s | success (0 errors; only `declaration uses sorry` and a `module` hint on `import Mathlib`) |
| 49189134798 | ba45383 | same, plus a `decide +kernel`-with-`sorry`-fallback probe of the s = 18 Paley instance | 4m33s | success (0 errors) |

Total CI time about 8m12s of the 150 minute cap. The `ALLOW_SORRY` file is still present; the audit shows `sorryAx` for every pinned declaration except `SignedEquiv.symm` (which lists `sorryAx, Quot.sound`), as expected.

## Pinned declarations (all in namespace `TwinHad`)

| # | Declaration | File |
|---|---|---|
| defs | `IsTwinFactor`, `IsTwinPair`, `core`, `twinH`, `SignedEquiv`, `rowProdSum`, `rookAdj` | `lean/TwinHad/Defs.lean` |
| 1 | `IsTwinFactor.mul_transpose` | `Statements.lean` |
| 2 | `twinH_hadamard` | `Statements.lean` |
| 3 | `twinH_neg_neg` | `Statements.lean` |
| 4 | `twinH_transpose` | `Statements.lean` |
| 5 | `recognition_converse` (theorem), `tripleEquiv` (def, proof of `eq` by `simpa` from `recognition_converse`; compiled) | `Statements.lean` |
| 6 | `SignedEquiv.symm` (def; its `eq` field is `sorry`), `rowProdSum_equiv` | `Statements.lean` |
| 7 | `rect_value` | `Statements.lean` |
| 8 | `border_not_marked` | `Statements.lean` |
| 9 | `finite_marked` | `Statements.lean` |
| 10 | `rook_product_form` | `Statements.lean` |
| 11 | `recognition` | `Theorems.lean` |
| 12 | `paley` (def), `paley17_twinFactor`, `paley19_twinFactor`, `instance_s18` | `Instance.lean` |

`lean/TwinHadAudit.lean` has one `#print axioms` for each theorem/def above except the plain definitions.

## Hypotheses and choices beyond the brief

1. `IsTwinPair s A C` (a structure in `Defs.lean`) packages `Even s`, `card I + 1 = s`, `card X = s + 1`, `IsTwinFactor A`, `IsTwinFactor C`. I wrote the order of `A` as `card I + 1 = s` instead of `card I = s - 1` to avoid natural-number subtraction. Equivalent for `s >= 1`; every statement also assumes `4 <= s` or `14 <= s`.
2. `rookAdj p p' := p != p' and (p.1 = p'.1 or p.2 = p'.2)` is a named definition used in `rook_product_form`.
3. `rook_product_form` assumes `card I = card I'` and `card X = card X'` separately (brief), not only the product.
4. `recognition_converse` and `tripleEquiv` take no twin-pair hypotheses (the entry rule needs only `eps^2 = 1`). The brief did not ask for any.
5. `twinH_neg_neg` has no hypotheses; `twinH_transpose` states only the `(-A, C)` form under `IsTwinPair`. See ambiguity 1.
6. `rowProdSum_equiv` needs `Fintype` on both index types and no `DecidableEq`.
7. `Instance.lean` uses `s = 18` (Paley on `Fin 17` and `Fin 19`, with `paley p` defined as `chi(j - i)` via an `Exists` over `Fin p`), not `s = 14`, to avoid building the order-15 tournament in Lean. It imports only `Defs`, so a slow instance cannot block `Statements`; `Theorems` imports it (so that `recognition` and its witness live in one build).
8. `SignedEquiv.rs/cs` are indexed by the source type for both row and column signs, as in the brief.

## Ambiguities and findings

1. **`twinH_transpose` is sign-agnostic.** The paper says transposing replaces "`A` by `-A` or `C` by `-C`, whichever is skew". Since `twinH` depends on `A` and `C` only through the product `A i j * C x y` in the off-case, `twinH (-A) C = twinH A (-C)`, and the brief's single form `(twinH A C)^T = twinH (-A) C` is true whether `A` or `C` is the skew one. The mirror confirms both forms at `s = 6, ..., 14` (A symmetric and A skew cases).
2. **Lines can be marked.** Mirror output at `s = 14`: some four-row quadruples on a line `{i} x X` have `|S| = 140 = s^2 - 4s`. So `finite_marked` correctly includes the line disjuncts; do not try to strengthen it to "rectangle only". (At `s = 10` a line `I x {x}` also reaches 60.)
3. **Exclusion fails below 14, as expected.** Mirror at `s = 8, 10, 12`: non-rectangle, non-line quadruples (border + 3 rows at `s = 8`, `2+2/4-distinct` and line cases) reach the threshold or come close, consistent with the paper restricting the claim to `s >= 14`.
4. The brief's proof route (case 4) for `m = q` at `s = 14` bounds `|S| <= 138`; mirror max for `2+2/4 distinct` (paired side `I`) over 3000 samples at `s = 14` is 124 < 140.
5. The `decide +kernel` probe (second run): for both `paley 17` and `paley 19`, the fields `odd`, `diag`, `rowsum`, `gram` and `skew` were closed by `decide +kernel` (the `sorry` fallbacks are reported unreachable by the unused-tactic linter; `Instance.lean` builds in about 15 s). The fields `offdiag` and `symm` fell back to `sorry` in both. I did not see the error message (swallowed by `first`) and have no diagnosis yet; inference: a decidability/elaboration issue specific to those two statement shapes, not kernel cost. Next round: state them as separate lemmas without `first` to read the error, or prove them by `unfold paley; split_ifs` / `decide` on `Fin 17` directly. `instance_s18` compiles from the field lemmas.
6. `import Mathlib` in `Prelude.lean` gives a harmless lake hint about the `module` system.

## Mirror (`rounds/mirror.py`, ran in 3 s)

Checks `IsTwinFactor` (including the matrix form `M M^T = mI - J`), `twinH` Hadamard, `H(-A,-C) = H(A,C)`, `H^T = H(-A,C) = H(A,-C)`, `rect_value` on all rectangles, and thresholds on 3000 random quadruples per type, at `s = 6, 8, 10, 12, 14` (inputs: Paley on 5, 7, 9, 11, 13 and the order-15 doubly regular tournament from a skew Hadamard matrix of order 16).

```
s=6 (C skew): twin factors ok, Hadamard=True, H(-A,-C)=H=True, H^T=H(-A,C)=H(A,-C)=True, rect_value: 210/210 rectangles have S=s^2-4s=12
   non-rectangle max |S| over samples (threshold 12): 4dist/4dist=12, 2+2/4dist(paired I)=12, 4dist/2+2(paired X)=12, 3+1/any=12, 2+1+1/any=12, line {i}xX=12, line Ix{x}=12, border+3 dist/dist=12, border+2+1=12, border+3 line=12
   (s < 14: marked non-rectangles may occur; exclusion is only claimed for s >= 14)
s=8 (A skew): twin factors ok, Hadamard=True, H(-A,-C)=H=True, H^T=H(-A,C)=H(A,-C)=True, rect_value: 756/756 rectangles have S=s^2-4s=32
   non-rectangle max |S| over samples (threshold 32): 4dist/4dist=24, 2+2/4dist(paired I)=32, 4dist/2+2(paired X)=24, 3+1/any=8, 2+1+1/any=16, line {i}xX=32, line Ix{x}=32, border+3 dist/dist=32, border+2+1=16, border+3 line=16
   (s < 14: marked non-rectangles may occur; exclusion is only claimed for s >= 14)
s=10 (C skew): twin factors ok, Hadamard=True, H(-A,-C)=H=True, H^T=H(-A,C)=H(A,-C)=True, rect_value: 1980/1980 rectangles have S=s^2-4s=60
   non-rectangle max |S| over samples (threshold 60): 4dist/4dist=28, 2+2/4dist(paired I)=36, 4dist/2+2(paired X)=44, 3+1/any=12, 2+1+1/any=28, line {i}xX=36, line Ix{x}=60, border+3 dist/dist=28, border+2+1=20, border+3 line=28
   (s < 14: marked non-rectangles may occur; exclusion is only claimed for s >= 14)
s=12 (A skew): twin factors ok, Hadamard=True, H(-A,-C)=H=True, H^T=H(-A,C)=H(A,-C)=True, rect_value: 4290/4290 rectangles have S=s^2-4s=96
   non-rectangle max |S| over samples (threshold 96): 4dist/4dist=48, 2+2/4dist(paired I)=64, 4dist/2+2(paired X)=56, 3+1/any=16, 2+1+1/any=32, line {i}xX=64, line Ix{x}=48, border+3 dist/dist=32, border+2+1=24, border+3 line=24
   (s < 14: marked non-rectangles may occur; exclusion is only claimed for s >= 14)
s=14 (C skew): twin factors ok, Hadamard=True, H(-A,-C)=H=True, H^T=H(-A,C)=H(A,-C)=True, rect_value: 8190/8190 rectangles have S=s^2-4s=140
   non-rectangle max |S| over samples (threshold 140): 4dist/4dist=76, 2+2/4dist(paired I)=124, 4dist/2+2(paired X)=100, 3+1/any=20, 2+1+1/any=36, line {i}xX=140, line Ix{x}=84, border+3 dist/dist=76, border+2+1=28, border+3 line=44
   s=14: every sampled non-line, non-rectangle quadruple has |S| < 140; lines may be marked (allowed by finite_marked)
mirror OK
```

## Full text of the statement files

### `lean/TwinHad/Defs.lean`

```lean
import TwinHad.Prelude

/-! Definitions for "twin Hadamard matrices determine their factors" (paper Section 1.1). -/

namespace TwinHad

open Finset Matrix

/-- Twin factor of odd order `card ι` (paper §1.1): zero diagonal, `±1` off the diagonal, symmetric
if the order is `1 mod 4`, skew if `3 mod 4`, zero row sums, and `M Mᵀ = m I - J` (stated off the
diagonal as `gram`; the matrix form is `IsTwinFactor.mul_transpose`). -/
structure IsTwinFactor {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : Prop where
  odd : Odd (Fintype.card ι)
  diag : ∀ i, M i i = 0
  offdiag : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1
  rowsum : ∀ i, ∑ j, M i j = 0
  gram : ∀ i j, i ≠ j → ∑ k, M i k * M j k = -1
  symm : Fintype.card ι % 4 = 1 → ∀ i j, M j i = M i j
  skew : Fintype.card ι % 4 = 3 → ∀ i j, M j i = -M i j

/-- A twin pair at an even `s`: twin factors of orders `s - 1` (on `I`) and `s + 1` (on `X`).
The order of `A` is recorded as `card I + 1 = s` (equivalent to `card I = s - 1` for `s ≥ 1`). -/
structure IsTwinPair {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (s : ℕ) (A : Matrix I I ℤ) (C : Matrix X X ℤ) : Prop where
  even : Even s
  card_I : Fintype.card I + 1 = s
  card_X : Fintype.card X = s + 1
  factor_A : IsTwinFactor A
  factor_C : IsTwinFactor C

section
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

/-- Core entries (paper's entry rule), rows and columns indexed by `I × X`. -/
def core (A : Matrix I I ℤ) (C : Matrix X X ℤ) : Matrix (I × X) (I × X) ℤ :=
  Matrix.of fun p q => if p.2 = q.2 then 1 else if p.1 = q.1 then -1 else A p.1 q.1 * C p.2 q.2

/-- The bordered twin Hadamard matrix `H(A, C)`; the index `none` is the border row and column,
all of whose entries are `1`. -/
def twinH (A : Matrix I I ℤ) (C : Matrix X X ℤ) :
    Matrix (Option (I × X)) (Option (I × X)) ℤ :=
  Matrix.of fun a b =>
    match a, b with
    | some p, some q => core A C p q
    | _, _ => 1

end

/-- Signed equivalence `P H Qᵀ = H'`: row `a ↦ σ a` with sign `rs a`, column `b ↦ τ b` with sign
`cs b`. -/
structure SignedEquiv {α β : Type*} (H : Matrix α α ℤ) (H' : Matrix β β ℤ) where
  σ : α ≃ β
  τ : α ≃ β
  rs : α → ℤ
  cs : α → ℤ
  rs_sign : ∀ a, rs a = 1 ∨ rs a = -1
  cs_sign : ∀ b, cs b = 1 ∨ cs b = -1
  eq : ∀ a b, H' (σ a) (τ b) = rs a * cs b * H a b

/-- Four-row sum `S` of a set `R` of rows: the sum over columns of the product of the entries of
the rows of `R`. -/
def rowProdSum {α : Type*} [Fintype α] (H : Matrix α α ℤ) (R : Finset α) : ℤ :=
  ∑ b, ∏ a ∈ R, H a b

/-- Adjacency in the rook graph on `I × X`: distinct points sharing a coordinate. -/
def rookAdj {I X : Type*} (p p' : I × X) : Prop :=
  p ≠ p' ∧ (p.1 = p'.1 ∨ p.2 = p'.2)

end TwinHad
```

### `lean/TwinHad/Statements.lean`

```lean
import TwinHad.Defs

/-! Pinned statements 1-10 (R-01: all bodies `sorry`). -/

namespace TwinHad

open Finset Matrix

section Factor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pinned 1. Matrix form of the twin-factor relation `M Mᵀ = m I - J`. -/
theorem IsTwinFactor.mul_transpose {M : Matrix ι ι ℤ} (h : IsTwinFactor M) :
    M * Mᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ) - Matrix.of (fun _ _ => (1 : ℤ)) := by
  sorry

end Factor

section Twin

variable {I X I' X' : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype I'] [DecidableEq I'] [Fintype X'] [DecidableEq X']

/-- Pinned 2. `H(A, C)` is a Hadamard matrix of order `s²`. -/
theorem twinH_hadamard {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 4 ≤ s) (hp : IsTwinPair s A C) :
    twinH A C * (twinH A C)ᵀ = ((s : ℤ) ^ 2) • (1 : Matrix (Option (I × X)) (Option (I × X)) ℤ) := by
  sorry

/-- Pinned 3. Changing both signs leaves `H(A, C)` unchanged (no hypotheses). -/
theorem twinH_neg_neg (A : Matrix I I ℤ) (C : Matrix X X ℤ) :
    twinH (-A) (-C) = twinH A C := by
  sorry

/-- Pinned 4. Transposing replaces `A` by `-A` (equivalently `C` by `-C`). -/
theorem twinH_transpose {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 4 ≤ s) (hp : IsTwinPair s A C) :
    (twinH A C)ᵀ = twinH (-A) C := by
  sorry

/-- Pinned 5a (converse of Theorem 1, entrywise form). A triple `(f, g, ε)` preserves the entries
of the twin Hadamard matrix under `Equiv.optionCongr (Equiv.prodCongr f g)`. -/
theorem recognition_converse (f : I ≃ I') (g : X ≃ X') (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    {A : Matrix I I ℤ} {C : Matrix X X ℤ} {A' : Matrix I' I' ℤ} {C' : Matrix X' X' ℤ}
    (hA : ∀ i j, A' (f i) (f j) = ε * A i j) (hC : ∀ x y, C' (g x) (g y) = ε * C x y) :
    ∀ a b, twinH A' C' ((Equiv.optionCongr (Equiv.prodCongr f g)) a)
        ((Equiv.optionCongr (Equiv.prodCongr f g)) b) = twinH A C a b := by
  sorry

/-- Pinned 5b. The signed equivalence given by a triple (all signs `1`). -/
def tripleEquiv (f : I ≃ I') (g : X ≃ X') (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    {A : Matrix I I ℤ} {C : Matrix X X ℤ} {A' : Matrix I' I' ℤ} {C' : Matrix X' X' ℤ}
    (hA : ∀ i j, A' (f i) (f j) = ε * A i j) (hC : ∀ x y, C' (g x) (g y) = ε * C x y) :
    SignedEquiv (twinH A C) (twinH A' C') where
  σ := Equiv.optionCongr (Equiv.prodCongr f g)
  τ := Equiv.optionCongr (Equiv.prodCongr f g)
  rs := fun _ => 1
  cs := fun _ => 1
  rs_sign := fun _ => Or.inl rfl
  cs_sign := fun _ => Or.inl rfl
  eq := fun a b => by simpa using recognition_converse f g ε hε hA hC a b

end Twin

section Equiv

variable {α β : Type*}

/-- Pinned 6a. The inverse signed equivalence. -/
def SignedEquiv.symm {H : Matrix α α ℤ} {H' : Matrix β β ℤ} (E : SignedEquiv H H') :
    SignedEquiv H' H where
  σ := E.σ.symm
  τ := E.τ.symm
  rs := fun b => E.rs (E.σ.symm b)
  cs := fun b => E.cs (E.τ.symm b)
  rs_sign := fun b => E.rs_sign _
  cs_sign := fun b => E.cs_sign _
  eq := by sorry

variable [Fintype α] [Fintype β]

/-- Pinned 6b. The four-row invariant transforms by the product of the row signs. -/
theorem rowProdSum_equiv {H : Matrix α α ℤ} {H' : Matrix β β ℤ} (E : SignedEquiv H H')
    (R : Finset α) (hR : R.card = 4) :
    rowProdSum H' (R.map E.σ.toEmbedding) = (∏ a ∈ R, E.rs a) * rowProdSum H R := by
  sorry

end Equiv

section Four

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- Pinned 7. Every rectangle `{i, j} × {x, y}` has `S = s² - 4s`. -/
theorem rect_value {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 4 ≤ s) (hp : IsTwinPair s A C) {i j : I} {x y : X} (hij : i ≠ j) (hxy : x ≠ y) :
    rowProdSum (twinH A C)
        ({some (i, x), some (i, y), some (j, x), some (j, y)} : Finset (Option (I × X))) =
      (s : ℤ) ^ 2 - 4 * s := by
  sorry

/-- Pinned 8. For `s ≥ 14` no quadruple containing the border row is marked. -/
theorem border_not_marked {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (hR : R.card = 4) (hb : none ∈ R) :
    |rowProdSum (twinH A C) R| ≠ (s : ℤ) ^ 2 - 4 * s := by
  sorry

/-- Pinned 9. For `s ≥ 14` a marked quadruple of finite rows is a rectangle or lies on a line. -/
theorem finite_marked {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (hR : R.card = 4) (hb : none ∉ R)
    (hm : |rowProdSum (twinH A C) R| = (s : ℤ) ^ 2 - 4 * s) :
    (∃ i j x y, i ≠ j ∧ x ≠ y ∧
        R = {some (i, x), some (i, y), some (j, x), some (j, y)}) ∨
      (∃ i, ∀ a ∈ R, ∃ x, a = some (i, x)) ∨
      (∃ x, ∀ a ∈ R, ∃ i, a = some (i, x)) := by
  sorry

end Four

section Rook

variable {I X I' X' : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype I'] [DecidableEq I'] [Fintype X'] [DecidableEq X']

/-- Pinned 10. A bijection of `I × X` onto `I' × X'` that maps adjacent points to adjacent points
(forward direction only), with `2 ≤ card I < card X`, is a product of bijections. -/
theorem rook_product_form (σ : I × X ≃ I' × X')
    (hI : Fintype.card I = Fintype.card I') (hX : Fintype.card X = Fintype.card X')
    (h2 : 2 ≤ Fintype.card I) (hlt : Fintype.card I < Fintype.card X)
    (hadj : ∀ p p' : I × X, rookAdj p p' → rookAdj (σ p) (σ p')) :
    ∃ (f : I ≃ I') (g : X ≃ X'), ∀ p, σ p = (f p.1, g p.2) := by
  sorry

end Rook

end TwinHad
```

### `lean/TwinHad/Theorems.lean`

```lean
import TwinHad.Statements
import TwinHad.Instance

/-! Pinned statement 11: Theorem 1 of the paper for even `s ≥ 14` (R-01: `sorry`). -/

namespace TwinHad

open Finset Matrix

variable {I X I' X' : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype I'] [DecidableEq I'] [Fintype X'] [DecidableEq X']

/-- Pinned 11. Every signed equivalence between twin Hadamard matrices at an even `s ≥ 14` fixes the
border row and column, and acts on both rows and columns by one product map `(i, x) ↦ (f i, g x)`,
up to a common sign, where `f, g, ε` transport the twin pair. -/
theorem recognition {s : ℕ} (hs : 14 ≤ s) {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    {A' : Matrix I' I' ℤ} {C' : Matrix X' X' ℤ}
    (hp : IsTwinPair s A C) (hp' : IsTwinPair s A' C')
    (E : SignedEquiv (twinH A C) (twinH A' C')) :
    E.σ none = none ∧ E.τ none = none ∧
      ∃ (f : I ≃ I') (g : X ≃ X') (ε c : ℤ), (ε = 1 ∨ ε = -1) ∧ (c = 1 ∨ c = -1) ∧
        (∀ i x, E.σ (some (i, x)) = some (f i, g x)) ∧
        (∀ i x, E.τ (some (i, x)) = some (f i, g x)) ∧
        (∀ a, E.rs a = c) ∧ (∀ b, E.cs b = c) ∧
        (∀ i j, A' (f i) (f j) = ε * A i j) ∧ (∀ x y, C' (g x) (g y) = ε * C x y) := by
  sorry

end TwinHad
```

### `lean/TwinHad/Instance.lean` (probe form, as pushed)

```lean
import TwinHad.Defs

/-! Pinned statement 12: an explicit twin pair at `s = 18` (Paley on `Fin 17` and `Fin 19`), so the
hypotheses of `recognition` are satisfiable. R-01 probe: each field tries `decide +kernel`
and falls back to `sorry` (the audit output shows `sorryAx` iff a fallback was used). -/

namespace TwinHad

/-- Paley matrix on `Fin p`: `χ(j - i)` with `χ` the quadratic character, `0` at `0`. -/
def paley (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun i j => if i = j then 0 else if ∃ y : Fin p, y * y = j - i then 1 else -1

/-- Pinned 12a. The Paley matrix on `Fin 17` is a twin factor (conference graph). -/
theorem paley17_twinFactor : IsTwinFactor (paley 17) where
  odd := by first | (rw [Fintype.card_fin]; decide) | sorry
  diag := by first | decide +kernel | sorry
  offdiag := by first | decide +kernel | sorry
  rowsum := by first | decide +kernel | sorry
  gram := by first | decide +kernel | sorry
  symm := by first | decide +kernel | sorry
  skew := by first | decide +kernel | sorry

/-- Pinned 12b. The Paley matrix on `Fin 19` is a twin factor (doubly regular tournament). -/
theorem paley19_twinFactor : IsTwinFactor (paley 19) where
  odd := by first | (rw [Fintype.card_fin]; decide) | sorry
  diag := by first | decide +kernel | sorry
  offdiag := by first | decide +kernel | sorry
  rowsum := by first | decide +kernel | sorry
  gram := by first | decide +kernel | sorry
  symm := by first | decide +kernel | sorry
  skew := by first | decide +kernel | sorry

/-- Pinned 12c. `(paley 17, paley 19)` is a twin pair at `s = 18`. -/
theorem instance_s18 : IsTwinPair 18 (paley 17) (paley 19) where
  even := by decide
  card_I := by simp
  card_X := by simp
  factor_A := paley17_twinFactor
  factor_C := paley19_twinFactor

end TwinHad
```
