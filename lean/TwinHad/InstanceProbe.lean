import TwinHad.Instance

/-! Temporary diagnostics: why did `decide +kernel` fail on `offdiag` and `symm` in R-01?
(Remove once diagnosed.) -/

namespace TwinHad

theorem probe_offdiag17 :
    ∀ i j : Fin 17, i ≠ j → paley 17 i j = 1 ∨ paley 17 i j = -1 := by decide +kernel

theorem probe_symm17 : ∀ i j : Fin 17, paley 17 j i = paley 17 i j := by decide +kernel

end TwinHad
