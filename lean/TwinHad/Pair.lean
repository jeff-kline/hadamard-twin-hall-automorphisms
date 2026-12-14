import TwinHad.Defs

/-! Parity facts for a twin pair: exactly one factor is skew. -/

namespace TwinHad

section
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}

theorem IsTwinPair.mod_cases (hp : IsTwinPair s A C) :
    (Fintype.card I % 4 = 3 ∧ Fintype.card X % 4 = 1) ∨
      (Fintype.card I % 4 = 1 ∧ Fintype.card X % 4 = 3) := by
  obtain ⟨k, hk⟩ := hp.even
  have h1 := hp.card_I
  have h2 := hp.card_X
  omega

/-- Transposing the product `A i j * C x y` flips its sign. -/
theorem IsTwinPair.flip (hp : IsTwinPair s A C) (i j : I) (x y : X) :
    A j i * C y x = -(A i j * C x y) := by
  rcases hp.mod_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hp.factor_A.skew h1 i j, hp.factor_C.symm h2 x y]; ring
  · rw [hp.factor_A.symm h1 i j, hp.factor_C.skew h2 x y]; ring

/-- The corner cancellation `(A_ij + A_ji)(C_xy + C_yx) = 0`. -/
theorem IsTwinPair.corner_zero (hp : IsTwinPair s A C) (i j : I) (x y : X) :
    (A j i + A i j) * (C y x + C x y) = 0 := by
  rcases hp.mod_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hp.factor_A.skew h1 i j]; ring
  · rw [hp.factor_C.skew h2 x y]; ring

end

end TwinHad
