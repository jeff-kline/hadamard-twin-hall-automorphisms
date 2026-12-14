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
