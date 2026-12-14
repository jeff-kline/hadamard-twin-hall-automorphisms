import TwinHad.Defs

/-! Generic lemmas on a twin factor `M` (BRIEF L0-L4). -/

namespace TwinHad

open Finset

/-- A product of `±1` values is `±1`. -/
theorem prod_pm_one {α : Type*} (T : Finset α) (f : α → ℤ)
    (hf : ∀ t ∈ T, f t = 1 ∨ f t = -1) :
    (∏ t ∈ T, f t) = 1 ∨ (∏ t ∈ T, f t) = -1 := by
  refine Finset.prod_induction f (fun a => a = 1 ∨ a = -1) ?_ (Or.inl rfl) hf
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem abs_mul_le_one_of {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- (L0) Removing a set `W` of terms changes the absolute sum by at most the sum over `W`. -/
theorem abs_sum_compl_le {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ) (W : Finset α) :
    |∑ z ∈ Wᶜ, f z| ≤ |∑ z, f z| + ∑ z ∈ W, |f z| := by
  have h1 := Finset.abs_sum_le_sum_abs f W
  have h2 := Finset.sum_add_sum_compl W f
  have h3 := neg_abs_le (∑ z, f z)
  have h4 := le_abs_self (∑ z, f z)
  have h5 := neg_abs_le (∑ z ∈ W, f z)
  have h6 := le_abs_self (∑ z ∈ W, f z)
  rw [abs_le]
  constructor <;> linarith

/-- (L0, `|f| ≤ 1`) -/
theorem abs_sum_compl_le_card {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ)
    (hf : ∀ z, |f z| ≤ 1) (W : Finset α) :
    |∑ z ∈ Wᶜ, f z| ≤ (Fintype.card α : ℤ) - W.card := by
  have h1 := Finset.abs_sum_le_sum_abs f Wᶜ
  have h2 : ∑ z ∈ Wᶜ, |f z| ≤ ∑ z ∈ Wᶜ, (1 : ℤ) := Finset.sum_le_sum (fun z _ => hf z)
  have h3 : ∑ z ∈ Wᶜ, (1 : ℤ) = ((Fintype.card α - W.card : ℕ) : ℤ) := by
    rw [Finset.sum_const, Finset.card_compl]; simp
  have h4 := Finset.card_le_univ W
  have h5 : ((Fintype.card α - W.card : ℕ) : ℤ) = (Fintype.card α : ℤ) - W.card := by
    rw [Nat.cast_sub h4]
  linarith

/-- A sum of terms bounded by `1` over `W`, vanishing on `Z ⊆ W`, is at most `|W| - |Z|`. -/
theorem abs_sum_le_of_zero {α : Type*} [DecidableEq α] (g : α → ℤ) (hg : ∀ z, |g z| ≤ 1)
    (W Z : Finset α) (hZ : Z ⊆ W) (hz : ∀ z ∈ Z, g z = 0) :
    |∑ z ∈ W, g z| ≤ (W.card : ℤ) - Z.card := by
  have h0 := Finset.sum_sdiff hZ (f := g)
  have h00 : ∑ z ∈ Z, g z = 0 := Finset.sum_eq_zero hz
  have h1 : ∑ z ∈ W, g z = ∑ z ∈ W \ Z, g z := by linarith
  have h2 := Finset.abs_sum_le_sum_abs g (W \ Z)
  have h3 : ∑ z ∈ W \ Z, |g z| ≤ ∑ z ∈ W \ Z, (1 : ℤ) := Finset.sum_le_sum (fun z _ => hg z)
  have h4 : ∑ z ∈ W \ Z, (1 : ℤ) = ((W.card - Z.card : ℕ) : ℤ) := by
    rw [Finset.sum_const, Finset.card_sdiff_of_subset hZ]; simp
  have h5 : ((W.card - Z.card : ℕ) : ℤ) = (W.card : ℤ) - Z.card :=
    Nat.cast_sub (Finset.card_le_card hZ)
  rw [h1]
  linarith

section Factor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}

theorem IsTwinFactor.abs_le_one (h : IsTwinFactor M) (i j : ι) : |M i j| ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp [h.diag]
  · rcases h.offdiag i j hij with h1 | h1 <;> simp [h1]

/-- (L3) off the diagonal an entry squares to `1`. -/
theorem IsTwinFactor.mul_self_offdiag (h : IsTwinFactor M) {i j : ι} (hij : i ≠ j) :
    M i j * M i j = 1 := by
  rcases h.offdiag i j hij with h1 | h1 <;> simp [h1]

/-- (L1) -/
theorem IsTwinFactor.abs_sum_compl_row (h : IsTwinFactor M) {W : Finset ι} {x : ι} (hx : x ∈ W) :
    |∑ z ∈ Wᶜ, M x z| ≤ (W.card : ℤ) - 1 := by
  have h1 : ∑ z ∈ Wᶜ, M x z = -∑ z ∈ W, M x z := by
    have a1 := Finset.sum_add_sum_compl W (M x)
    have a2 := h.rowsum x
    linarith
  rw [h1, abs_neg]
  have := abs_sum_le_of_zero (M x) (h.abs_le_one x) W {x} (by simpa using hx)
    (by simp [h.diag])
  simpa using this

/-- (L2) -/
theorem IsTwinFactor.abs_sum_compl_gram (h : IsTwinFactor M) {W : Finset ι} {x y : ι}
    (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    |∑ z ∈ Wᶜ, M x z * M y z| ≤ (W.card : ℤ) - 1 := by
  have h1 : ∑ z ∈ Wᶜ, M x z * M y z = -1 - ∑ z ∈ W, M x z * M y z := by
    have a1 := Finset.sum_add_sum_compl W (fun z => M x z * M y z)
    have a2 := h.gram x y hxy
    linarith
  have hsub : ({x, y} : Finset ι) ⊆ W := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have h2 := abs_sum_le_of_zero (fun z => M x z * M y z)
    (fun z => abs_mul_le_one_of (h.abs_le_one x z) (h.abs_le_one y z)) W {x, y} hsub
    (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [h.diag])
  have hc : ((({x, y} : Finset ι).card : ℕ) : ℤ) = 2 := by simp [Finset.card_pair hxy]
  rw [hc] at h2
  have h3 := abs_le.mp h2
  rw [h1, abs_le]
  constructor <;> linarith [h3.1, h3.2]

/-- Exact value of the Gram sum off a pair of rows. -/
theorem IsTwinFactor.sum_compl_pair_gram (h : IsTwinFactor M) {x y : ι} (hxy : x ≠ y) :
    ∑ z ∈ ({x, y} : Finset ι)ᶜ, M x z * M y z = -1 := by
  have h0 := Finset.sum_add_sum_compl ({x, y} : Finset ι) (fun z => M x z * M y z)
  rw [Finset.sum_pair hxy, h.diag x, h.diag y] at h0
  have := h.gram x y hxy
  linarith

end Factor

theorem sign_core {α : Type*} (S A B : Finset α) (g : α → ℤ)
    (hAB : A.card + B.card = S.card) (hgA : ∀ z ∈ A, g z = 1) (hgB : ∀ z ∈ B, g z = -1)
    (hsplit : ∀ f : α → ℤ, ∑ z ∈ A, f z + ∑ z ∈ B, f z = ∑ z ∈ S, f z)
    (hAS : A ⊆ S) (hBS : B ⊆ S) :
    ∃ e : ℕ, |∑ z ∈ S, g z| = (S.card : ℤ) - 2 * e ∧
      ∀ h : α → ℤ, (∀ z ∈ S, |h z| ≤ 1) → |∑ z ∈ S, h z * g z| ≤ |∑ z ∈ S, h z| + 2 * e := by
  have hsA : ∑ z ∈ A, g z = (A.card : ℤ) := by rw [Finset.sum_eq_card_nsmul hgA]; simp
  have hsB : ∑ z ∈ B, g z = -(B.card : ℤ) := by rw [Finset.sum_eq_card_nsmul hgB]; simp
  have hAB' : (A.card : ℤ) + B.card = S.card := by exact_mod_cast hAB
  refine ⟨min A.card B.card, ?_, ?_⟩
  · have h := hsplit g
    rcases le_total A.card B.card with hle | hle
    · rw [min_eq_left hle, ← h, hsA, hsB]
      have hle' : (A.card : ℤ) ≤ B.card := by exact_mod_cast hle
      have hnp : (A.card : ℤ) + -(B.card : ℤ) ≤ 0 := by linarith
      rw [abs_of_nonpos hnp]
      linarith
    · rw [min_eq_right hle, ← h, hsA, hsB]
      have hle' : (B.card : ℤ) ≤ A.card := by exact_mod_cast hle
      have hnn : 0 ≤ (A.card : ℤ) + -(B.card : ℤ) := by linarith
      rw [abs_of_nonneg hnn]
      linarith
  · intro h hh
    have e1 := hsplit h
    have e2 : ∑ z ∈ S, h z * g z = ∑ z ∈ A, h z - ∑ z ∈ B, h z := by
      have a0 := hsplit (fun z => h z * g z)
      have a1 : ∑ z ∈ A, h z * g z = ∑ z ∈ A, h z :=
        Finset.sum_congr rfl (fun z hz => by rw [hgA z hz, mul_one])
      have a2 : ∑ z ∈ B, h z * g z = -∑ z ∈ B, h z := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun z hz => by rw [hgB z hz, mul_neg_one])
      linarith
    have bound : ∀ D : Finset α, D ⊆ S → |∑ z ∈ D, h z| ≤ (D.card : ℤ) := by
      intro D hD
      calc |∑ z ∈ D, h z| ≤ ∑ z ∈ D, |h z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ D, (1 : ℤ) := Finset.sum_le_sum (fun z hz => hh z (hD hz))
        _ = D.card := by simp
    have bA := abs_le.mp (bound A hAS)
    have bB := abs_le.mp (bound B hBS)
    have h1 := neg_abs_le (∑ z ∈ S, h z)
    have h2 := le_abs_self (∑ z ∈ S, h z)
    rw [abs_le]
    rcases le_total A.card B.card with hle | hle
    · rw [min_eq_left hle]
      have hle' : (A.card : ℤ) ≤ B.card := by exact_mod_cast hle
      constructor <;> linarith [bA.1, bA.2, bB.1, bB.2]
    · rw [min_eq_right hle]
      have hle' : (B.card : ℤ) ≤ A.card := by exact_mod_cast hle
      constructor <;> linarith [bA.1, bA.2, bB.1, bB.2]

/-- Generic sign-counting lemma: for a `±1` function `g` on `S` there is `e` (the minority
count) with `|∑ g| = |S| - 2e` and `|∑ h g| ≤ |∑ h| + 2e` for every `h` bounded by `1`. -/
theorem sign_lemma {α : Type*} (S : Finset α) (g : α → ℤ) (hg : ∀ z ∈ S, g z = 1 ∨ g z = -1) :
    ∃ e : ℕ, |∑ z ∈ S, g z| = (S.card : ℤ) - 2 * e ∧
      ∀ h : α → ℤ, (∀ z ∈ S, |h z| ≤ 1) → |∑ z ∈ S, h z * g z| ≤ |∑ z ∈ S, h z| + 2 * e := by
  classical
  refine sign_core S (S.filter (fun z => g z = 1)) (S.filter (fun z => ¬ g z = 1)) g
    (Finset.card_filter_add_card_filter_not (s := S) (fun z => g z = 1))
    (fun z hz => (Finset.mem_filter.mp hz).2) ?_
    (fun f => Finset.sum_filter_add_sum_filter_not S (fun z => g z = 1) f)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  intro z hz
  have h' := Finset.mem_filter.mp hz
  rcases hg z h'.1 with h1 | h1
  · exact absurd h1 h'.2
  · exact h1

/-- (L4) For a finite set `T` of rows (e.g. four rows) of a twin factor: with `e` the minority
count of the sign of `∏_{t ∈ T} M t z` on `z ∉ T`, the absolute sum of that product is
`(card ι - |T|) - 2e`, and each "all rows but `t₀`" product has absolute sum at most the omitted
row's partial sum over `T \ {t₀}` plus `2e`. -/
theorem IsTwinFactor.four_row {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (h : IsTwinFactor M) (T : Finset ι) :
    ∃ e : ℕ, |∑ z ∈ Tᶜ, ∏ t ∈ T, M t z| = (Fintype.card ι : ℤ) - T.card - 2 * e ∧
      ∀ t₀ ∈ T, |∑ z ∈ Tᶜ, ∏ t ∈ T.erase t₀, M t z| ≤
        |∑ z ∈ T.erase t₀, M t₀ z| + 2 * e := by
  have hpm : ∀ z ∈ Tᶜ, (∏ t ∈ T, M t z) = 1 ∨ (∏ t ∈ T, M t z) = -1 := by
    intro z hz
    have hz' : z ∉ T := Finset.mem_compl.mp hz
    exact prod_pm_one T (fun t => M t z)
      (fun t ht => h.offdiag t z (by rintro rfl; exact hz' ht))
  obtain ⟨e, he1, he2⟩ := sign_lemma (Tᶜ) (fun z => ∏ t ∈ T, M t z) hpm
  have hc : ((Tᶜ).card : ℤ) = (Fintype.card ι : ℤ) - T.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ T)]
  refine ⟨e, by rw [he1, hc], ?_⟩
  intro t₀ ht₀
  have hterm : ∀ z ∈ Tᶜ, ∏ t ∈ T.erase t₀, M t z = M t₀ z * ∏ t ∈ T, M t z := by
    intro z hz
    have hne : t₀ ≠ z := by rintro rfl; exact (Finset.mem_compl.mp hz) ht₀
    rw [← Finset.mul_prod_erase T (fun t => M t z) ht₀, ← mul_assoc, h.mul_self_offdiag hne,
      one_mul]
  have hb := he2 (M t₀) (fun z _ => h.abs_le_one t₀ z)
  rw [Finset.sum_congr rfl hterm]
  have hrow : ∑ z ∈ Tᶜ, M t₀ z = -∑ z ∈ T.erase t₀, M t₀ z := by
    have a1 := Finset.sum_add_sum_compl T (M t₀)
    have a2 := Finset.sum_erase T (f := M t₀) (a := t₀) (h.diag t₀)
    have a3 := h.rowsum t₀
    linarith
  have hr2 : |∑ z ∈ Tᶜ, M t₀ z| = |∑ z ∈ T.erase t₀, M t₀ z| := by rw [hrow, abs_neg]
  linarith [hb, hr2]

end TwinHad
