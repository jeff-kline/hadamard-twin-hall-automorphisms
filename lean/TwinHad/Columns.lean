import TwinHad.Factor

/-! Column decomposition of `rowProdSum (twinH A C) R`: border column, region / strips / corners.
Throughout `Rf : Finset (I × X)` is the set of finite rows of `R`, `U = Rf.image Prod.fst` and
`W = Rf.image Prod.snd` are the used first / second indices. -/

namespace TwinHad

open Finset

section Split

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- Split a double sum over `I × X` into the four regions determined by `U ⊆ I`, `W ⊆ X`. -/
theorem sum_split4 (U : Finset I) (W : Finset X) (F : I → X → ℤ) :
    ∑ p : I × X, F p.1 p.2 =
      ∑ k ∈ Uᶜ, ∑ z ∈ Wᶜ, F k z + ∑ k ∈ U, ∑ z ∈ Wᶜ, F k z +
        ∑ k ∈ Uᶜ, ∑ z ∈ W, F k z + ∑ k ∈ U, ∑ z ∈ W, F k z := by
  have h0 : ∑ p : I × X, F p.1 p.2 = ∑ k, ∑ z, F k z :=
    Fintype.sum_prod_type (fun p : I × X => F p.1 p.2)
  have h1 : ∑ k, ∑ z, F k z = ∑ k ∈ U, ∑ z, F k z + ∑ k ∈ Uᶜ, ∑ z, F k z :=
    (Finset.sum_add_sum_compl U (fun k => ∑ z, F k z)).symm
  have h2 : ∀ k, ∑ z, F k z = ∑ z ∈ W, F k z + ∑ z ∈ Wᶜ, F k z :=
    fun k => (Finset.sum_add_sum_compl W (F k)).symm
  rw [h0, h1]
  simp only [h2, Finset.sum_add_distrib]
  ring

end Split

section Core

variable {I X : Type*} [DecidableEq I] [DecidableEq X] {A : Matrix I I ℤ} {C : Matrix X X ℤ}

theorem core_sameX {p q : I × X} (h : p.2 = q.2) : core A C p q = 1 := by
  simp [core, h]

theorem core_sameI {p q : I × X} (h2 : p.2 ≠ q.2) (h1 : p.1 = q.1) : core A C p q = -1 := by
  simp [core, h1, h2]

theorem core_off {p q : I × X} (h2 : p.2 ≠ q.2) (h1 : p.1 ≠ q.1) :
    core A C p q = A p.1 q.1 * C p.2 q.2 := by
  simp [core, h1, h2]

theorem core_sameX' {i j : I} {x y : X} (h : x = y) : core A C (i, x) (j, y) = 1 :=
  core_sameX h

theorem core_sameI' {i j : I} {x y : X} (h2 : x ≠ y) (h1 : i = j) :
    core A C (i, x) (j, y) = -1 :=
  core_sameI h2 h1

theorem core_off' {i j : I} {x y : X} (h2 : x ≠ y) (h1 : i ≠ j) :
    core A C (i, x) (j, y) = A i j * C x y :=
  core_off h2 h1

end Core

section Strips

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {A : Matrix I I ℤ} {C : Matrix X X ℤ}

theorem abs_core_le_one (hA : IsTwinFactor A) (hC : IsTwinFactor C) (p q : I × X) :
    |core A C p q| ≤ 1 := by
  by_cases h2 : p.2 = q.2
  · rw [core_sameX h2]; simp
  by_cases h1 : p.1 = q.1
  · rw [core_sameI h2 h1]; simp
  · rw [core_off h2 h1]
    exact abs_mul_le_one_of (hA.abs_le_one _ _) (hC.abs_le_one _ _)

theorem abs_prod_core_le_one (hA : IsTwinFactor A) (hC : IsTwinFactor C) (Rf : Finset (I × X))
    (p : I × X) : |∏ a ∈ Rf, core A C a p| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun a _ => abs_nonneg _) (fun a _ => abs_core_le_one hA hC a p)

/-- Corners: at most `|U| * |W|` columns, each contributing at most `1`. -/
theorem abs_corner_le (hA : IsTwinFactor A) (hC : IsTwinFactor C) (Rf : Finset (I × X))
    (U : Finset I) (W : Finset X) :
    |∑ k ∈ U, ∑ z ∈ W, ∏ a ∈ Rf, core A C a (k, z)| ≤ (U.card : ℤ) * W.card := by
  calc |∑ k ∈ U, ∑ z ∈ W, ∏ a ∈ Rf, core A C a (k, z)|
      ≤ ∑ k ∈ U, |∑ z ∈ W, ∏ a ∈ Rf, core A C a (k, z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ U, (W.card : ℤ) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        calc |∑ z ∈ W, ∏ a ∈ Rf, core A C a (k, z)|
            ≤ ∑ z ∈ W, |∏ a ∈ Rf, core A C a (k, z)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ z ∈ W, (1 : ℤ) :=
              Finset.sum_le_sum (fun z _ => abs_prod_core_le_one hA hC Rf (k, z))
          _ = W.card := by simp
    _ = (U.card : ℤ) * W.card := by simp

/-- Region `k ∉ U`, `z ∉ W`: every entry is `A * C`, and the product factors. -/
theorem prod_core_region (Rf : Finset (I × X)) {k : I} {z : X}
    (hk : k ∉ Rf.image Prod.fst) (hz : z ∉ Rf.image Prod.snd) :
    ∏ a ∈ Rf, core A C a (k, z) = (∏ a ∈ Rf, A a.1 k) * ∏ a ∈ Rf, C a.2 z := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun a ha => ?_)
  have h1 : a.1 ≠ k := fun e => hk (Finset.mem_image.mpr ⟨a, ha, e⟩)
  have h2 : a.2 ≠ z := fun e => hz (Finset.mem_image.mpr ⟨a, ha, e⟩)
  exact core_off h2 h1

/-- The region sum factors as `F_A * F_C`. -/
theorem region_sum (Rf : Finset (I × X)) :
    ∑ k ∈ (Rf.image Prod.fst)ᶜ, ∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf, core A C a (k, z) =
      (∑ k ∈ (Rf.image Prod.fst)ᶜ, ∏ a ∈ Rf, A a.1 k) *
        ∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf, C a.2 z := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun z hz => ?_))
  exact prod_core_region Rf (Finset.mem_compl.mp hk) (Finset.mem_compl.mp hz)

/-- Strip `z ∉ W` at a first index `k`: rows with first index `k` give `-1`, the others `A * C`. -/
theorem prod_core_strip_fst (Rf : Finset (I × X)) (k : I) {z : X}
    (hz : z ∉ Rf.image Prod.snd) :
    ∏ a ∈ Rf, core A C a (k, z) =
      (-1) ^ (Rf.filter (fun a => a.1 = k)).card *
        ((∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), A a.1 k) *
          ∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), C a.2 z) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Rf (fun a => a.1 = k)]
  congr 1
  · exact Finset.prod_eq_pow_card (fun a ha =>
      core_sameI (fun e => hz (Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, e⟩))
        (Finset.mem_filter.mp ha).2)
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have ha' := Finset.mem_filter.mp ha
    exact core_off (fun e => hz (Finset.mem_image.mpr ⟨a, ha'.1, e⟩)) ha'.2

/-- The strip at first index `k` has the absolute value of the `C`-sum over the rows with other
first index. -/
theorem abs_strip_fst (hA : IsTwinFactor A) (Rf : Finset (I × X)) (k : I) :
    |∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf, core A C a (k, z)| =
      |∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), C a.2 z| := by
  have hu : (∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), A a.1 k) = 1 ∨
      (∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), A a.1 k) = -1 :=
    prod_pm_one _ _ (fun a ha => hA.offdiag _ _ (Finset.mem_filter.mp ha).2)
  have hterm : ∀ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf, core A C a (k, z) =
      ((-1) ^ (Rf.filter (fun a => a.1 = k)).card * ∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), A a.1 k) *
        ∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), C a.2 z := by
    intro z hz
    rw [prod_core_strip_fst Rf k (Finset.mem_compl.mp hz)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, abs_mul]
  have hc : |(-1 : ℤ) ^ (Rf.filter (fun a => a.1 = k)).card *
      ∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), A a.1 k| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rcases hu with h | h <;> simp [h]
  rw [hc, one_mul]

/-- Strip `k ∉ U` at a second index `z`: rows with second index `z` give `1`, the others `A * C`. -/
theorem prod_core_strip_snd (Rf : Finset (I × X)) {k : I} (hk : k ∉ Rf.image Prod.fst) (z : X) :
    ∏ a ∈ Rf, core A C a (k, z) =
      (∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), A a.1 k) *
        ∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), C a.2 z := by
  rw [← Finset.prod_filter_mul_prod_filter_not Rf (fun a => a.2 = z)]
  have h1 : ∏ a ∈ Rf.filter (fun a => a.2 = z), core A C a (k, z) = 1 :=
    Finset.prod_eq_one (fun a ha => core_sameX (Finset.mem_filter.mp ha).2)
  rw [h1, one_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun a ha => ?_)
  have ha' := Finset.mem_filter.mp ha
  exact core_off ha'.2 (fun e => hk (Finset.mem_image.mpr ⟨a, ha'.1, e⟩))

theorem abs_strip_snd (hC : IsTwinFactor C) (Rf : Finset (I × X)) (z : X) :
    |∑ k ∈ (Rf.image Prod.fst)ᶜ, ∏ a ∈ Rf, core A C a (k, z)| =
      |∑ k ∈ (Rf.image Prod.fst)ᶜ, ∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), A a.1 k| := by
  have hv : (∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), C a.2 z) = 1 ∨
      (∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), C a.2 z) = -1 :=
    prod_pm_one _ _ (fun a ha => hC.offdiag _ _ (Finset.mem_filter.mp ha).2)
  have hterm : ∀ k ∈ (Rf.image Prod.fst)ᶜ, ∏ a ∈ Rf, core A C a (k, z) =
      (∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), C a.2 z) *
        ∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), A a.1 k := by
    intro k hk
    rw [prod_core_strip_snd Rf (Finset.mem_compl.mp hk) z]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, abs_mul]
  have hc : |∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), C a.2 z| = 1 := by
    rcases hv with h | h <;> simp [h]
  rw [hc, one_mul]

end Strips

section Decomp

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- The border column contributes `1`; the border row contributes a factor `1`, so only the finite
rows `Finset.eraseNone R` matter. -/
theorem rowProdSum_twinH (A : Matrix I I ℤ) (C : Matrix X X ℤ) (R : Finset (Option (I × X))) :
    rowProdSum (twinH A C) R = 1 + ∑ p : I × X, ∏ a ∈ Finset.eraseNone R, core A C a p := by
  unfold rowProdSum
  rw [Fintype.sum_option]
  congr 1
  · apply Finset.prod_eq_one
    intro a _
    cases a <;> rfl
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.prod_eraseNone (fun a => core A C a p)]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    cases a <;> rfl

/-- Full decomposition into border, region, strips and corners (all over the finite rows `Rf`). -/
theorem rowProdSum_decomp (A : Matrix I I ℤ) (C : Matrix X X ℤ) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) :
    rowProdSum (twinH A C) R =
      1 + ∑ k ∈ (Rf.image Prod.fst)ᶜ, ∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf, core A C a (k, z) +
        ∑ k ∈ Rf.image Prod.fst, ∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf, core A C a (k, z) +
        ∑ k ∈ (Rf.image Prod.fst)ᶜ, ∑ z ∈ Rf.image Prod.snd, ∏ a ∈ Rf, core A C a (k, z) +
        ∑ k ∈ Rf.image Prod.fst, ∑ z ∈ Rf.image Prod.snd, ∏ a ∈ Rf, core A C a (k, z) := by
  subst hRf
  rw [rowProdSum_twinH]
  have e : ∑ p : I × X, ∏ a ∈ Finset.eraseNone R, core A C a p =
      ∑ p : I × X, (fun k z => ∏ a ∈ Finset.eraseNone R, core A C a (k, z)) p.1 p.2 := rfl
  rw [e, sum_split4 ((Finset.eraseNone R).image Prod.fst) ((Finset.eraseNone R).image Prod.snd)
    (fun k z => ∏ a ∈ Finset.eraseNone R, core A C a (k, z))]
  ring

end Decomp

end TwinHad
