import TwinHad.Defs

/-! Pinned statement 12: an explicit twin pair at `s = 18` (Paley on `Fin 17` and `Fin 19`), so the
hypotheses of `recognition` are satisfiable. -/

namespace TwinHad

/-- Paley matrix on `Fin p`: `χ(j - i)` with `χ` the quadratic character, `0` at `0`. -/
def paley (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun i j => if i = j then 0 else if ∃ y : Fin p, y * y = j - i then 1 else -1

theorem paley_offdiag (p : ℕ) [NeZero p] :
    ∀ i j : Fin p, i ≠ j → paley p i j = 1 ∨ paley p i j = -1 := by
  intro i j hij
  simp only [paley, Matrix.of_apply, if_neg hij]
  by_cases h : ∃ y : Fin p, y * y = j - i
  · left; rw [if_pos h]
  · right; rw [if_neg h]

/-- The Paley matrix on `Fin 17` is symmetric (`-1 = 4 * 4` is a square mod 17). -/
theorem paley17_symm : ∀ i j : Fin 17, paley 17 j i = paley 17 i j := by
  have h4 : ∀ y : Fin 17, (4 * y) * (4 * y) = -(y * y) := by decide
  have hn : ∀ i j : Fin 17, -(j - i) = i - j := by decide
  have key : ∀ i j : Fin 17,
      (∃ y : Fin 17, y * y = j - i) ↔ (∃ y : Fin 17, y * y = i - j) := by
    intro i j
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨4 * y, by rw [h4, hy]; exact hn i j⟩
    · rintro ⟨y, hy⟩
      exact ⟨4 * y, by rw [h4, hy]; exact hn j i⟩
  intro i j
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun e => h e.symm
    simp only [paley, Matrix.of_apply, if_neg h, if_neg h']
    by_cases hc : ∃ y : Fin 17, y * y = j - i
    · rw [if_pos hc, if_pos ((key i j).mp hc)]
    · rw [if_neg hc, if_neg (fun h2 : (∃ y : Fin 17, y * y = i - j) => hc ((key i j).mpr h2))]

/-- Pinned 12a. The Paley matrix on `Fin 17` is a twin factor (conference graph). -/
theorem paley17_twinFactor : IsTwinFactor (paley 17) where
  odd := by rw [Fintype.card_fin]; decide
  diag := by decide +kernel
  offdiag := paley_offdiag 17
  rowsum := by decide +kernel
  gram := by decide +kernel
  symm := fun _ => paley17_symm
  skew := by decide +kernel

/-- Pinned 12b. The Paley matrix on `Fin 19` is a twin factor (doubly regular tournament). -/
theorem paley19_twinFactor : IsTwinFactor (paley 19) where
  odd := by rw [Fintype.card_fin]; decide
  diag := by decide +kernel
  offdiag := paley_offdiag 19
  rowsum := by decide +kernel
  gram := by decide +kernel
  symm := fun h => absurd h (by rw [Fintype.card_fin]; decide)
  skew := by decide +kernel

/-- Pinned 12c. `(paley 17, paley 19)` is a twin pair at `s = 18`. -/
theorem instance_s18 : IsTwinPair 18 (paley 17) (paley 19) where
  even := by decide
  card_I := by simp
  card_X := by simp
  factor_A := paley17_twinFactor
  factor_C := paley19_twinFactor

end TwinHad
