import TwinHad.Pair
import TwinHad.Columns

/-! Auxiliary proof of `twinH_hadamard` (wired into `Statements.lean`). -/

namespace TwinHad

open Finset Matrix

/-- A double sum of a product of a function of `k` and a function of `z` factors. -/
theorem d1 {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℤ) (u : κ → ℤ) :
    ∑ k, ∑ z, f k * u z = (∑ k, f k) * ∑ z, u z :=
  (Finset.sum_mul_sum _ _ _ _).symm

/-- A double sum of a product of two such products factors into two inner products. -/
theorem dd {ι κ : Type*} [Fintype ι] [Fintype κ] (f g : ι → ℤ) (u w : κ → ℤ) :
    ∑ k, ∑ z, (f k * u z) * (g k * w z) = (∑ k, f k * g k) * ∑ z, u z * w z := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun z _ => ?_))
  ring

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- one-hot indicator -/
def oh (a : ι) : ι → ℤ := fun b => if a = b then 1 else 0

theorem s_one_one : ∑ k : ι, (1 : ℤ) * 1 = Fintype.card ι := by simp
theorem s_one_oh (j : ι) : ∑ k : ι, (1 : ℤ) * oh j k = 1 := by simp [oh]
theorem s_oh_one (i : ι) : ∑ k : ι, oh i k * (1 : ℤ) = 1 := by simp [oh]
theorem s_oh_negone (i : ι) : ∑ k : ι, oh i k * (-1 : ℤ) = -1 := by simp [oh]
theorem s_negone_oh (j : ι) : ∑ k : ι, (-1 : ℤ) * oh j k = -1 := by simp [oh]
theorem s_negone_negone : ∑ k : ι, (-1 : ℤ) * (-1) = Fintype.card ι := by simp

theorem s_oh_oh (i j : ι) : ∑ k : ι, oh i k * oh j k = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    have h1 : ∑ k : ι, oh i k * oh i k = oh i i * oh i i :=
      Finset.sum_eq_single i (fun b _ hb => by simp [oh, Ne.symm hb])
        (fun h => absurd (Finset.mem_univ i) h)
    rw [h1]
    simp [oh]
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases hk : i = k
    · have : j ≠ k := fun e => h (hk.trans e.symm)
      simp [oh, hk, this]
    · simp [oh, hk]

variable {M : Matrix ι ι ℤ}

theorem s_oh_M (i j : ι) : ∑ k : ι, oh i k * M j k = M j i := by simp [oh]
theorem s_M_oh (i j : ι) : ∑ k : ι, M i k * oh j k = M i j := by simp [oh]
theorem s_one_M (hM : IsTwinFactor M) (j : ι) : ∑ k : ι, (1 : ℤ) * M j k = 0 := by
  simp [hM.rowsum j]
theorem s_M_one (hM : IsTwinFactor M) (i : ι) : ∑ k : ι, M i k * (1 : ℤ) = 0 := by
  simp [hM.rowsum i]
theorem s_negone_M (hM : IsTwinFactor M) (j : ι) : ∑ k : ι, (-1 : ℤ) * M j k = 0 := by
  simp [hM.rowsum j]
theorem s_M_negone (hM : IsTwinFactor M) (i : ι) : ∑ k : ι, M i k * (-1 : ℤ) = 0 := by
  simp [hM.rowsum i]

theorem s_M_M (hM : IsTwinFactor M) (i j : ι) :
    ∑ k : ι, M i k * M j k = (if i = j then (1 : ℤ) else 0) * (Fintype.card ι : ℤ) - 1 := by
  by_cases h : i = j
  · subst h
    have hsq : ∀ k, M i k * M i k = 1 - oh i k := by
      intro k
      by_cases hk : i = k
      · subst hk; simp [hM.diag, oh]
      · rcases hM.offdiag i k hk with h1 | h1 <;> simp [h1, oh, hk]
    simp only [hsq]
    rw [Finset.sum_sub_distrib]
    simp [oh]
  · rw [if_neg h, hM.gram i j h]
    ring

end Sums

section Main

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {A : Matrix I I ℤ} {C : Matrix X X ℤ}

theorem core_eq_sum (hA : ∀ i, A i i = 0) (hC : ∀ x, C x x = 0) (i : I) (x : X) (k : I) (z : X) :
    core A C (i, x) (k, z) = 1 * oh x z + oh i k * (-1) + oh i k * oh x z + A i k * C x z := by
  by_cases h1 : x = z <;> by_cases h2 : i = k <;> simp [core, oh, h1, h2, hA, hC]

theorem core_rowsum (hA : IsTwinFactor A) (hC : IsTwinFactor C) (i : I) (x : X) :
    ∑ q : I × X, core A C (i, x) q = (Fintype.card I : ℤ) - Fintype.card X + 1 := by
  rw [Fintype.sum_prod_type]
  simp only [core_eq_sum hA.diag hC.diag, Finset.sum_add_distrib, d1]
  have e1 : ∑ k : I, (1 : ℤ) = Fintype.card I := by simp
  have e2 : ∑ z : X, oh x z = 1 := by simp [oh]
  have e3 : ∑ k : I, oh i k = 1 := by simp [oh]
  have e4 : ∑ z : X, (-1 : ℤ) = -(Fintype.card X : ℤ) := by simp
  simp only [e1, e2, e3, e4, hA.rowsum i, hC.rowsum x]
  ring

theorem core_gram {s : ℕ} (hp : IsTwinPair s A C) (i : I) (x : X) (j : I) (y : X) :
    ∑ q : I × X, core A C (i, x) q * core A C (j, y) q =
      (s : ℤ) ^ 2 * ((if i = j then (1 : ℤ) else 0) * (if x = y then 1 else 0)) - 1 := by
  have hA := hp.factor_A
  have hC := hp.factor_C
  have hq : (Fintype.card I : ℤ) = (s : ℤ) - 1 := by have := hp.card_I; omega
  have hr : (Fintype.card X : ℤ) = (s : ℤ) + 1 := by have := hp.card_X; omega
  rw [Fintype.sum_prod_type]
  simp only [core_eq_sum hA.diag hC.diag, add_mul, mul_add, Finset.sum_add_distrib, dd]
  simp only [s_one_one, s_one_oh, s_oh_one, s_oh_negone, s_negone_oh, s_negone_negone, s_oh_oh,
    s_oh_M, s_M_oh, s_one_M hA, s_M_one hA, s_negone_M hC, s_M_negone hC, s_M_M hA, s_M_M hC]
  simp only [hq, hr]
  linear_combination hp.flip i j x y

theorem twinH_hadamard_aux {s : ℕ} (hs : 4 ≤ s) (hp : IsTwinPair s A C) :
    twinH A C * (twinH A C)ᵀ =
      ((s : ℤ) ^ 2) • (1 : Matrix (Option (I × X)) (Option (I × X)) ℤ) := by
  have hA := hp.factor_A
  have hC := hp.factor_C
  have hq : (Fintype.card I : ℤ) = (s : ℤ) - 1 := by have := hp.card_I; omega
  have hr : (Fintype.card X : ℤ) = (s : ℤ) + 1 := by have := hp.card_X; omega
  have hb1 : ∀ a, twinH A C a none = 1 := by intro a; cases a <;> rfl
  have hb2 : ∀ b, twinH A C none b = 1 := by intro b; cases b <;> rfl
  have hc : ∀ p q, twinH A C (some p) (some q) = core A C p q := fun _ _ => rfl
  have hrow : ∀ i x, ∑ q : I × X, core A C (i, x) q = -1 := by
    intro i x
    rw [core_rowsum hA hC, hq, hr]
    ring
  have hef : ∀ (i j : I) (x y : X), (if i = j ∧ x = y then (1 : ℤ) else 0) =
      (if i = j then 1 else 0) * (if x = y then 1 else 0) := by
    intro i j x y
    by_cases h1 : i = j <;> by_cases h2 : x = y <;> simp [h1, h2]
  have hgram := core_gram hp
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [Fintype.sum_option]
  rcases a with _ | ⟨i, x⟩ <;> rcases b with _ | ⟨j, y⟩
  · simp [hb1, hb2, hq, hr] <;> ring
  · simp only [hb1, hb2, hc, one_mul, mul_one, hrow]
    simp
  · simp only [hb1, hb2, hc, one_mul, mul_one, hrow]
    simp
  · simp only [hb1, hc, one_mul, hgram, Option.some.injEq, Prod.mk.injEq, hef]
    ring

end Main

end TwinHad
