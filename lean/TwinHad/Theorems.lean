import TwinHad.Statements
import TwinHad.Instance
import TwinHad.Recover

/-! Pinned statement 11: Theorem 1 of the paper for even `s ≥ 14` . -/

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
        (∀ i j, A' (f i) (f j) = ε * A i j) ∧ (∀ x y, C' (g x) (g y) = ε * C x y) :=
  recognition_aux hs hp hp' E

/-- Pinned 12 (the equivalence criterion after Theorem 1). For even `s ≥ 14`, two twin Hadamard
matrices are signed-equivalent exactly when the twin pairs are isomorphic by a pair of bijections and
a common sign `ε`. -/
theorem equiv_iff {s : ℕ} (hs : 14 ≤ s) {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    {A' : Matrix I' I' ℤ} {C' : Matrix X' X' ℤ}
    (hp : IsTwinPair s A C) (hp' : IsTwinPair s A' C') :
    Nonempty (SignedEquiv (twinH A C) (twinH A' C')) ↔
      ∃ (f : I ≃ I') (g : X ≃ X') (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
        (∀ i j, A' (f i) (f j) = ε * A i j) ∧ (∀ x y, C' (g x) (g y) = ε * C x y) := by
  constructor
  · rintro ⟨E⟩
    obtain ⟨-, -, f, g, ε, c, hε, -, -, -, -, -, hA, hC⟩ := recognition hs hp hp' E
    exact ⟨f, g, ε, hε, hA, hC⟩
  · rintro ⟨f, g, ε, hε, hA, hC⟩
    exact ⟨tripleEquiv f g ε hε hA hC⟩

end TwinHad
