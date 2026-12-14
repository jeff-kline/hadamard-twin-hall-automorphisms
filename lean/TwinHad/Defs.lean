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
