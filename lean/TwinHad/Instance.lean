import TwinHad.Defs

/-! Pinned statement 12: an explicit twin pair at `s = 18` (Paley on `Fin 17` and `Fin 19`), so the
hypotheses of `recognition` are satisfiable. R-01: bodies `sorry`. -/

namespace TwinHad

/-- Paley matrix on `Fin p`: `χ(j - i)` with `χ` the quadratic character, `0` at `0`. -/
def paley (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun i j => if i = j then 0 else if ∃ y : Fin p, y * y = j - i then 1 else -1

/-- Pinned 12a. The Paley matrix on `Fin 17` is a twin factor (conference graph). -/
theorem paley17_twinFactor : IsTwinFactor (paley 17) := by
  sorry

/-- Pinned 12b. The Paley matrix on `Fin 19` is a twin factor (doubly regular tournament). -/
theorem paley19_twinFactor : IsTwinFactor (paley 19) := by
  sorry

/-- Pinned 12c. `(paley 17, paley 19)` is a twin pair at `s = 18`. -/
theorem instance_s18 : IsTwinPair 18 (paley 17) (paley 19) := by
  sorry

end TwinHad
