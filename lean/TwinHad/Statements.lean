import TwinHad.Defs
import TwinHad.Pair
import TwinHad.Hadamard
import TwinHad.RectAux
import TwinHad.Rook
import TwinHad.Exclude

/-! Pinned statements 1-10. -/

namespace TwinHad

open Finset Matrix

section Factor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pinned 1. Matrix form of the twin-factor relation `M Mᵀ = m I - J`. -/
theorem IsTwinFactor.mul_transpose {M : Matrix ι ι ℤ} (h : IsTwinFactor M) :
    M * Mᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ) - Matrix.of (fun _ _ => (1 : ℤ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hsq : ∀ k, M i k * M i k = 1 - if k = i then 1 else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [h.diag]
      · rcases h.offdiag i k (Ne.symm hk) with h1 | h1 <;> simp [h1, hk]
    simp only [hsq]
    rw [Finset.sum_sub_distrib]
    simp
  · rw [h.gram i j hij]
    simp [hij]

end Factor

section Twin

variable {I X I' X' : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype I'] [DecidableEq I'] [Fintype X'] [DecidableEq X']

/-- Pinned 2. `H(A, C)` is a Hadamard matrix of order `s²`. -/
theorem twinH_hadamard {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 4 ≤ s) (hp : IsTwinPair s A C) :
    twinH A C * (twinH A C)ᵀ = ((s : ℤ) ^ 2) • (1 : Matrix (Option (I × X)) (Option (I × X)) ℤ) :=
  twinH_hadamard_aux hs hp

/-- Pinned 3. Changing both signs leaves `H(A, C)` unchanged (no hypotheses). -/
theorem twinH_neg_neg (A : Matrix I I ℤ) (C : Matrix X X ℤ) :
    twinH (-A) (-C) = twinH A C := by
  ext a b
  rcases a with _ | p <;> rcases b with _ | q
  · rfl
  · rfl
  · rfl
  · show core (-A) (-C) p q = core A C p q
    simp only [core, Matrix.of_apply, Matrix.neg_apply, neg_mul_neg]

/-- Pinned 4. Transposing replaces `A` by `-A` (equivalently `C` by `-C`). -/
theorem twinH_transpose {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 4 ≤ s) (hp : IsTwinPair s A C) :
    (twinH A C)ᵀ = twinH (-A) C := by
  ext a b
  rcases a with _ | p <;> rcases b with _ | q
  · rfl
  · rfl
  · rfl
  · change core A C q p = core (-A) C p q
    simp only [core, Matrix.of_apply, Matrix.neg_apply]
    by_cases h1 : q.2 = p.2
    · rw [if_pos h1, if_pos h1.symm]
    · have h1' : ¬ p.2 = q.2 := fun h => h1 h.symm
      by_cases h2 : q.1 = p.1
      · rw [if_neg h1, if_neg h1', if_pos h2, if_pos h2.symm]
      · have h2' : ¬ p.1 = q.1 := fun h => h2 h.symm
        rw [if_neg h1, if_neg h1', if_neg h2, if_neg h2']
        have key := hp.flip p.1 q.1 p.2 q.2
        linarith

/-- Pinned 5a (converse of Theorem 1, entrywise form). A triple `(f, g, ε)` preserves the entries
of the twin Hadamard matrix under `Equiv.optionCongr (Equiv.prodCongr f g)`. -/
theorem recognition_converse (f : I ≃ I') (g : X ≃ X') (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    {A : Matrix I I ℤ} {C : Matrix X X ℤ} {A' : Matrix I' I' ℤ} {C' : Matrix X' X' ℤ}
    (hA : ∀ i j, A' (f i) (f j) = ε * A i j) (hC : ∀ x y, C' (g x) (g y) = ε * C x y) :
    ∀ a b, twinH A' C' ((Equiv.optionCongr (Equiv.prodCongr f g)) a)
        ((Equiv.optionCongr (Equiv.prodCongr f g)) b) = twinH A C a b := by
  intro a b
  rcases a with _ | ⟨i, x⟩ <;> rcases b with _ | ⟨j, y⟩
  · simp [twinH]
  · simp [twinH]
  · simp [twinH]
  · by_cases h1 : x = y <;> by_cases h2 : i = j <;> rcases hε with rfl | rfl <;>
      simp [twinH, core, h1, h2, hA, hC]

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
  eq := by
    intro a b
    have h := E.eq (E.σ.symm a) (E.τ.symm b)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    have hr := E.rs_sign (E.σ.symm a)
    have hc := E.cs_sign (E.τ.symm b)
    show H (E.σ.symm a) (E.τ.symm b) = E.rs (E.σ.symm a) * E.cs (E.τ.symm b) * H' a b
    rw [h]
    rcases hr with hr | hr <;> rcases hc with hc | hc <;> rw [hr, hc] <;> ring

variable [Fintype α] [Fintype β]

/-- Pinned 6b. The four-row invariant transforms by the product of the row signs. -/
theorem rowProdSum_equiv {H : Matrix α α ℤ} {H' : Matrix β β ℤ} (E : SignedEquiv H H')
    (R : Finset α) (hR : R.card = 4) :
    rowProdSum H' (R.map E.σ.toEmbedding) = (∏ a ∈ R, E.rs a) * rowProdSum H R := by
  have h1 : rowProdSum H' (R.map E.σ.toEmbedding) = ∑ b, ∏ a ∈ R, H' (E.σ a) (E.τ b) := by
    unfold rowProdSum
    rw [← Equiv.sum_comp E.τ]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact Finset.prod_map R E.σ.toEmbedding (fun a' => H' a' (E.τ b))
  rw [h1]
  unfold rowProdSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have e1 : ∏ a ∈ R, H' (E.σ a) (E.τ b) = ∏ a ∈ R, (E.rs a * E.cs b * H a b) :=
    Finset.prod_congr rfl (fun a _ => E.eq a b)
  have hcs : E.cs b ^ 4 = 1 := by
    rcases E.cs_sign b with h | h <;> norm_num [h]
  rw [e1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hR, hcs]
  ring

end Equiv

section Four

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- Pinned 7. Every rectangle `{i, j} × {x, y}` has `S = s² - 4s`. -/
theorem rect_value {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 4 ≤ s) (hp : IsTwinPair s A C) {i j : I} {x y : X} (hij : i ≠ j) (hxy : x ≠ y) :
    rowProdSum (twinH A C)
        ({some (i, x), some (i, y), some (j, x), some (j, y)} : Finset (Option (I × X))) =
      (s : ℤ) ^ 2 - 4 * s :=
  rect_value_aux hs hp hij hxy

/-- Pinned 8. For `s ≥ 14` no quadruple containing the border row is marked. -/
theorem border_not_marked {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (hR : R.card = 4) (hb : none ∈ R) :
    |rowProdSum (twinH A C) R| ≠ (s : ℤ) ^ 2 - 4 * s :=
  border_not_marked_aux hs hp R hR hb

/-- Pinned 9. For `s ≥ 14` a marked quadruple of finite rows is a rectangle or lies on a line. -/
theorem finite_marked {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (hR : R.card = 4) (hb : none ∉ R)
    (hm : |rowProdSum (twinH A C) R| = (s : ℤ) ^ 2 - 4 * s) :
    (∃ i j x y, i ≠ j ∧ x ≠ y ∧
        R = {some (i, x), some (i, y), some (j, x), some (j, y)}) ∨
      (∃ i, ∀ a ∈ R, ∃ x, a = some (i, x)) ∨
      (∃ x, ∀ a ∈ R, ∃ i, a = some (i, x)) :=
  finite_marked_aux hs hp R hR hb hm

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
    ∃ (f : I ≃ I') (g : X ≃ X'), ∀ p, σ p = (f p.1, g p.2) :=
  rook_product_form_aux σ hI hX h2 hlt hadj

end Rook

end TwinHad
