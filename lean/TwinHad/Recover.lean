import TwinHad.Statements

/-! Recovery of the product form of a signed equivalence (paper Section 2.3; R-04). -/

namespace TwinHad

open Finset Matrix

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem IsTwinFactor.neg {M : Matrix ι ι ℤ} (h : IsTwinFactor M) : IsTwinFactor (-M) where
  odd := h.odd
  diag := fun i => by simp [h.diag]
  offdiag := fun i j hij => by
    rcases h.offdiag i j hij with h1 | h1 <;> simp [h1]
  rowsum := fun i => by simp [Finset.sum_neg_distrib, h.rowsum]
  gram := fun i j hij => by simp [h.gram i j hij]
  symm := fun h4 i j => by simp [h.symm h4 i j]
  skew := fun h4 i j => by simp [h.skew h4 i j]

end Basic

section Gen

variable {I X I' X' : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype I'] [DecidableEq I'] [Fintype X'] [DecidableEq X']
  {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ} {A' : Matrix I' I' ℤ} {C' : Matrix X' X' ℤ}

theorem IsTwinPair.neg_left (hp : IsTwinPair s A C) : IsTwinPair s (-A) C :=
  ⟨hp.even, hp.card_I, hp.card_X, hp.factor_A.neg, hp.factor_C⟩

theorem twinH_none_left (A : Matrix I I ℤ) (C : Matrix X X ℤ) (q : Option (I × X)) :
    twinH A C none q = 1 := by
  cases q <;> rfl

theorem twinH_none_right (A : Matrix I I ℤ) (C : Matrix X X ℤ) (p : Option (I × X)) :
    twinH A C p none = 1 := by
  cases p <;> rfl

theorem twinH_some_some (A : Matrix I I ℤ) (C : Matrix X X ℤ) (p q : I × X) :
    twinH A C (some p) (some q) = core A C p q := rfl

theorem abs_prod_sign {α : Type*} (R : Finset α) (rs : α → ℤ) (h : ∀ a, rs a = 1 ∨ rs a = -1) :
    |∏ a ∈ R, rs a| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun a _ => by rcases h a with h | h <;> simp [h])

theorem abs_rowProdSum_map {α β : Type*} [Fintype α] [Fintype β] {H : Matrix α α ℤ}
    {H' : Matrix β β ℤ} (E : SignedEquiv H H') (R : Finset α) (hR : R.card = 4) :
    |rowProdSum H' (R.map E.σ.toEmbedding)| = |rowProdSum H R| := by
  rw [rowProdSum_equiv E R hR, abs_mul, abs_prod_sign R E.rs E.rs_sign, one_mul]

/-- The rectangle `{i, j} × {x, y}` as a set of rows. -/
def rect (i j : I) (x y : X) : Finset (Option (I × X)) :=
  {some (i, x), some (i, y), some (j, x), some (j, y)}

theorem rect_card {i j : I} {x y : X} (hij : i ≠ j) (hxy : x ≠ y) : (rect i j x y).card = 4 := by
  unfold rect
  rw [Finset.card_insert_of_notMem (by simp [hxy, hij]),
    Finset.card_insert_of_notMem (by simp [hij]), Finset.card_pair (by simp [hxy])]

theorem rect_marked (hs : 14 ≤ s) (hp : IsTwinPair s A C) {i j : I} {x y : X} (hij : i ≠ j)
    (hxy : x ≠ y) :
    (rect i j x y).card = 4 ∧
      |rowProdSum (twinH A C) (rect i j x y)| = (s : ℤ) ^ 2 - 4 * s := by
  refine ⟨rect_card hij hxy, ?_⟩
  have h := rect_value (by omega : 4 ≤ s) hp hij hxy
  have h14 : (14 : ℤ) ≤ s := by exact_mod_cast hs
  unfold rect
  rw [h, abs_of_nonneg (by nlinarith)]

theorem marked_unique (hs : 14 ≤ s) (hp : IsTwinPair s A C) {i j : I} {x y : X} (hij : i ≠ j)
    (hxy : x ≠ y) (R : Finset (Option (I × X))) (hR : R.card = 4)
    (hm : |rowProdSum (twinH A C) R| = (s : ℤ) ^ 2 - 4 * s) (h1 : some (i, x) ∈ R)
    (h2 : some (j, y) ∈ R) : R = rect i j x y := by
  have hb : none ∉ R := fun hb => border_not_marked hs hp R hR hb hm
  rcases finite_marked hs hp R hR hb hm with ⟨i0, j0, x0, y0, hij0, hxy0, hRe⟩ | ⟨i0, hl⟩ |
    ⟨x0, hl⟩
  · subst hRe
    simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl hxy
      | rfl
      | (ext a; simp only [rect, Finset.mem_insert, Finset.mem_singleton]; tauto)
  · exfalso
    obtain ⟨_, e1⟩ := hl _ h1
    obtain ⟨_, e2⟩ := hl _ h2
    exact hij ((Prod.mk.inj (Option.some.inj e1)).1.trans (Prod.mk.inj (Option.some.inj e2)).1.symm)
  · exfalso
    obtain ⟨_, e1⟩ := hl _ h1
    obtain ⟨_, e2⟩ := hl _ h2
    exact hxy ((Prod.mk.inj (Option.some.inj e1)).2.trans (Prod.mk.inj (Option.some.inj e2)).2.symm)

theorem adj_two_marked (hs : 14 ≤ s) (hp : IsTwinPair s A C) {p q : I × X} (h : rookAdj p q) :
    ∃ R1 R2 : Finset (Option (I × X)), R1 ≠ R2 ∧
      (R1.card = 4 ∧ |rowProdSum (twinH A C) R1| = (s : ℤ) ^ 2 - 4 * s) ∧
      (R2.card = 4 ∧ |rowProdSum (twinH A C) R2| = (s : ℤ) ^ 2 - 4 * s) ∧
      some p ∈ R1 ∧ some q ∈ R1 ∧ some p ∈ R2 ∧ some q ∈ R2 := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  obtain ⟨hne, hc⟩ := h
  rcases hc with hc | hc
  · change i = j at hc
    subst hc
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have hc1 : 1 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      have := hp.card_I
      omega
    obtain ⟨j1, j2, hj1, hj2, hj12⟩ := Finset.one_lt_card_iff.mp hc1
    have hj1' : j1 ≠ i := Finset.ne_of_mem_erase hj1
    have hj2' : j2 ≠ i := Finset.ne_of_mem_erase hj2
    refine ⟨rect i j1 x y, rect i j2 x y, ?_, rect_marked hs hp (Ne.symm hj1') hxy,
      rect_marked hs hp (Ne.symm hj2') hxy, ?_, ?_, ?_, ?_⟩
    · intro h
      have hm : some (j1, x) ∈ rect i j1 x y := by simp [rect]
      rw [h] at hm
      simp [rect, hj1', hj12] at hm
    all_goals simp [rect]
  · change x = y at hc
    subst hc
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hc1 : 1 < (Finset.univ.erase x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      have := hp.card_X
      have := hp.card_I
      omega
    obtain ⟨y1, y2, hy1, hy2, hy12⟩ := Finset.one_lt_card_iff.mp hc1
    have hy1' : y1 ≠ x := Finset.ne_of_mem_erase hy1
    have hy2' : y2 ≠ x := Finset.ne_of_mem_erase hy2
    refine ⟨rect i j x y1, rect i j x y2, ?_, rect_marked hs hp hij (Ne.symm hy1'),
      rect_marked hs hp hij (Ne.symm hy2'), ?_, ?_, ?_, ?_⟩
    · intro h
      have hm : some (i, y1) ∈ rect i j x y1 := by simp [rect]
      rw [h] at hm
      simp [rect, hy1', hy12] at hm
    all_goals simp [rect]

/-- Row sums of the core over the second coordinate. -/
theorem core_sum_snd (hC : IsTwinFactor C) (A : Matrix I I ℤ) (i j : I) (x : X) :
    ∑ y, core A C (i, x) (j, y) = if j = i then 2 - (Fintype.card X : ℤ) else 1 := by
  have hz : ∑ y ∈ Finset.univ.erase x, C x y = 0 := by
    have h := Finset.add_sum_erase Finset.univ (fun y => C x y) (Finset.mem_univ x)
    simp only [hC.diag, hC.rowsum] at h
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  have h1 : core A C (i, x) (j, x) = 1 := by simp [core]
  have h2 : ∀ y ∈ Finset.univ.erase x,
      core A C (i, x) (j, y) = if i = j then -1 else A i j * C x y := by
    intro y hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp [core, hxy]
  rw [h1, Finset.sum_congr rfl h2]
  by_cases hji : j = i
  · rw [if_pos hji]
    have hij : i = j := hji.symm
    have h3 : ∀ y ∈ Finset.univ.erase x, (if i = j then (-1 : ℤ) else A i j * C x y) = -1 :=
      fun y _ => if_pos hij
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, nsmul_eq_mul]
    have hge : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    have hc : ((Fintype.card X - 1 : ℕ) : ℤ) = (Fintype.card X : ℤ) - 1 := by omega
    rw [hc]
    ring
  · rw [if_neg hji]
    have hij : ¬ i = j := fun h => hji h.symm
    have h3 : ∀ y ∈ Finset.univ.erase x,
        (if i = j then (-1 : ℤ) else A i j * C x y) = A i j * C x y := fun y _ => if_neg hij
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, hz]
    ring

/-- Column sums of the core over the first coordinate. -/
theorem core_sum_fst (hA : IsTwinFactor A) (C : Matrix X X ℤ) (i : I) (x y : X) :
    ∑ j, core A C (i, x) (j, y) = if y = x then (Fintype.card I : ℤ) else -1 := by
  by_cases hyx : y = x
  · rw [if_pos hyx]
    simp [core, hyx.symm]
  · rw [if_neg hyx]
    have hxy : x ≠ y := fun h => hyx h.symm
    have hz : ∑ j ∈ Finset.univ.erase i, A i j = 0 := by
      have h := Finset.add_sum_erase Finset.univ (fun j => A i j) (Finset.mem_univ i)
      simp only [hA.diag, hA.rowsum] at h
      linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : core A C (i, x) (i, y) = -1 := by simp [core, hxy]
    have h2 : ∀ j ∈ Finset.univ.erase i, core A C (i, x) (j, y) = A i j * C x y := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [core, hxy, hij]
    rw [h1, Finset.sum_congr rfl h2, ← Finset.sum_mul, hz]
    ring

/-- Steps 1-3 of the recovery: the border is fixed and the finite rows move by a product map. -/
theorem recover_rows (hs : 14 ≤ s) (hp : IsTwinPair s A C) (hp' : IsTwinPair s A' C')
    (E : SignedEquiv (twinH A C) (twinH A' C')) :
    E.σ none = none ∧ ∃ (f : I ≃ I') (g : X ≃ X'), ∀ i x, E.σ (some (i, x)) = some (f i, g x) := by
  have hcI := hp.card_I
  have hcX := hp.card_X
  have hcI' := hp'.card_I
  have hcX' := hp'.card_X
  have hnone : E.σ none = none := by
    rcases hx : E.σ none with _ | ⟨a, b⟩
    · rfl
    · exfalso
      haveI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card I' by omega)
      haveI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card X' by omega)
      obtain ⟨j', hj'⟩ := exists_ne a
      obtain ⟨y', hy'⟩ := exists_ne b
      obtain ⟨hc, hm⟩ := rect_marked hs hp' (Ne.symm hj') (Ne.symm hy')
      have hmem : some (a, b) ∈ rect a j' b y' := by simp [rect]
      have hcard : ((rect a j' b y').map E.symm.σ.toEmbedding).card = 4 := by
        rw [Finset.card_map]; exact hc
      have hmem2 : none ∈ (rect a j' b y').map E.symm.σ.toEmbedding := by
        have h := Finset.mem_map_of_mem E.symm.σ.toEmbedding hmem
        have h0 : E.symm.σ.toEmbedding (some (a, b)) = none :=
          (E.σ.symm_apply_eq).mpr hx.symm
        rwa [h0] at h
      exact border_not_marked hs hp _ hcard hmem2
        ((abs_rowProdSum_map E.symm _ hc).trans hm)
  have hex : ∀ p, ∃ q, E.σ (some p) = some q := by
    intro p
    rcases hx : E.σ (some p) with _ | q
    · exfalso
      have := E.σ.injective (hx.trans hnone.symm)
      exact Option.some_ne_none p this
    · exact ⟨q, rfl⟩
  obtain ⟨σf, hσf⟩ : ∃ σf : I × X ≃ I' × X', ∀ p, E.σ (some p) = some (σf p) :=
    ⟨Equiv.removeNone E.σ, fun p => (Equiv.removeNone_some E.σ (hex p)).symm⟩
  have hadj : ∀ p q : I × X, rookAdj p q → rookAdj (σf p) (σf q) := by
    intro p q hpq
    obtain ⟨R1, R2, hne, ⟨hc1, hm1⟩, ⟨hc2, hm2⟩, h1p, h1q, h2p, h2q⟩ := adj_two_marked hs hp hpq
    have hne' : σf p ≠ σf q := fun h => hpq.1 (σf.injective h)
    by_contra hn
    have hn' : ¬ ((σf p).1 = (σf q).1 ∨ (σf p).2 = (σf q).2) := fun h => hn ⟨hne', h⟩
    obtain ⟨hn1, hn2⟩ := not_or.mp hn'
    have key : ∀ R : Finset (Option (I × X)), R.card = 4 →
        |rowProdSum (twinH A C) R| = (s : ℤ) ^ 2 - 4 * s → some p ∈ R → some q ∈ R →
        R.map E.σ.toEmbedding = rect (σf p).1 (σf q).1 (σf p).2 (σf q).2 := by
      intro R hc hm hpR hqR
      apply marked_unique hs hp' hn1 hn2
      · rw [Finset.card_map]; exact hc
      · rw [abs_rowProdSum_map E R hc]; exact hm
      · have h := Finset.mem_map_of_mem E.σ.toEmbedding hpR
        have h0 : E.σ.toEmbedding (some p) = some (σf p) := hσf p
        rwa [h0] at h
      · have h := Finset.mem_map_of_mem E.σ.toEmbedding hqR
        have h0 : E.σ.toEmbedding (some q) = some (σf q) := hσf q
        rwa [h0] at h
    exact hne (Finset.map_injective E.σ.toEmbedding
      ((key R1 hc1 hm1 h1p h1q).trans (key R2 hc2 hm2 h2p h2q).symm))
  obtain ⟨f, g, hfg⟩ := rook_product_form σf (by omega) (by omega) (by omega) (by omega) hadj
  refine ⟨hnone, f, g, fun i x => ?_⟩
  rw [hσf, hfg]

/-- The transposed signed equivalence, between `H(-A, C)` and `H(-A', C')`. -/
def transposeEquiv (hs : 4 ≤ s) (hp : IsTwinPair s A C) (hp' : IsTwinPair s A' C')
    (E : SignedEquiv (twinH A C) (twinH A' C')) :
    SignedEquiv (twinH (-A) C) (twinH (-A') C') where
  σ := E.τ
  τ := E.σ
  rs := E.cs
  cs := E.rs
  rs_sign := E.cs_sign
  cs_sign := E.rs_sign
  eq := fun a b => by
    have h1 : twinH (-A') C' (E.τ a) (E.σ b) = twinH A' C' (E.σ b) (E.τ a) := by
      rw [← twinH_transpose hs hp', Matrix.transpose_apply]
    have h2 : twinH (-A) C a b = twinH A C b a := by
      rw [← twinH_transpose hs hp, Matrix.transpose_apply]
    rw [h1, h2, E.eq b a]
    ring

theorem sign_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem sign_eq {r t : ℤ} (hr : r = 1 ∨ r = -1) (ht : t = 1 ∨ t = -1) (h : 1 = r * t * 1) :
    t = r := by
  rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> omega

theorem sign_lem1 {a a' c c' : ℤ} (hc' : c' = 1 ∨ c' = -1) (key : a' * c' = a * c) :
    a' = c * c' * a := by
  rcases hc' with rfl | rfl <;> linarith

theorem sign_lem2 {e a c c'' : ℤ} (he : e = 1 ∨ e = -1) (ha : a = 1 ∨ a = -1)
    (hc : c = 1 ∨ c = -1) (hc'' : c'' = 1 ∨ c'' = -1) (key : e * a * c'' = a * c) :
    c'' = e * c := by
  rcases he with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hc'' with rfl | rfl <;> omega

/-- Step 7: the global sign `ε`. -/
theorem eps_exists (hs : 14 ≤ s) (hp : IsTwinPair s A C) (hp' : IsTwinPair s A' C') (f : I ≃ I') (g : X ≃ X')
    (key : ∀ i j x y, i ≠ j → x ≠ y → A' (f i) (f j) * C' (g x) (g y) = A i j * C x y) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (∀ i j, A' (f i) (f j) = ε * A i j) ∧
      (∀ x y, C' (g x) (g y) = ε * C x y) := by
  have hcI := hp.card_I
  have hcX := hp.card_X
  obtain ⟨x0, y0, hx0⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card X by omega)
  obtain ⟨i0, j0, hij0⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card I by omega)
  have hc := hp.factor_C.offdiag x0 y0 hx0
  have hc' := hp'.factor_C.offdiag (g x0) (g y0) (g.injective.ne hx0)
  have hA : ∀ i j, A' (f i) (f j) = C x0 y0 * C' (g x0) (g y0) * A i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hp'.factor_A.diag, hp.factor_A.diag]
      ring
    · exact sign_lem1 hc' (key i j x0 y0 hij hx0)
  refine ⟨C x0 y0 * C' (g x0) (g y0), sign_mul hc hc', hA, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy
    rw [hp'.factor_C.diag, hp.factor_C.diag]
    ring
  · have h1 := key i0 j0 x y hij0 hxy
    rw [hA i0 j0] at h1
    exact sign_lem2 (sign_mul hc hc') (hp.factor_A.offdiag i0 j0 hij0)
      (hp.factor_C.offdiag x y hxy) (hp'.factor_C.offdiag _ _ (g.injective.ne hxy)) h1

theorem recognition_aux (hs : 14 ≤ s) (hp : IsTwinPair s A C) (hp' : IsTwinPair s A' C')
    (E : SignedEquiv (twinH A C) (twinH A' C')) :
    E.σ none = none ∧ E.τ none = none ∧
      ∃ (f : I ≃ I') (g : X ≃ X') (ε c : ℤ), (ε = 1 ∨ ε = -1) ∧ (c = 1 ∨ c = -1) ∧
        (∀ i x, E.σ (some (i, x)) = some (f i, g x)) ∧
        (∀ i x, E.τ (some (i, x)) = some (f i, g x)) ∧
        (∀ a, E.rs a = c) ∧ (∀ b, E.cs b = c) ∧
        (∀ i j, A' (f i) (f j) = ε * A i j) ∧ (∀ x y, C' (g x) (g y) = ε * C x y) := by
  have hs4 : 4 ≤ s := by omega
  have hcI := hp.card_I
  have hcX := hp.card_X
  have hcI' := hp'.card_I
  have hcX' := hp'.card_X
  obtain ⟨hσ, f, g, hfg⟩ := recover_rows hs hp hp' E
  obtain ⟨hτ, f', g', hfg'⟩ :=
    recover_rows hs hp.neg_left hp'.neg_left (transposeEquiv hs4 hp hp' E)
  have hτn : E.τ none = none := hτ
  have hτ' : ∀ i x, E.τ (some (i, x)) = some (f' i, g' x) := hfg'
  -- signs
  have hrs1 : ∀ b, E.cs b = E.rs none := by
    intro b
    have h := E.eq none b
    rw [hσ, twinH_none_left, twinH_none_left] at h
    exact sign_eq (E.rs_sign none) (E.cs_sign b) h
  have hrsc : ∀ a, E.rs a = E.rs none := by
    intro a
    have h := E.eq a none
    rw [hτn, twinH_none_right, twinH_none_right] at h
    exact (sign_eq (E.rs_sign a) (E.cs_sign none) h).symm.trans (hrs1 none)
  have hcc : E.rs none * E.rs none = 1 := by
    rcases E.rs_sign none with h | h <;> rw [h] <;> norm_num
  have hent : ∀ i x j y, core A' C' (f i, g x) (f' j, g' y) = core A C (i, x) (j, y) := by
    intro i x j y
    have h := E.eq (some (i, x)) (some (j, y))
    rw [hfg i x, hτ' j y, hrsc (some (i, x)), hrs1 (some (j, y)), hcc, one_mul,
      twinH_some_some, twinH_some_some] at h
    exact h
  have hr := card_cast_pair hp
  have hr' := card_cast_pair hp'
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i0⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hf'f : ∀ j, f' j = f j := by
    intro j
    have h1 : ∑ y, core A C (j, x0) (j, y) = ∑ y, core A' C' (f j, g x0) (f' j, g' y) :=
      Finset.sum_congr rfl (fun y _ => (hent j x0 j y).symm)
    have h2 : ∑ y, core A' C' (f j, g x0) (f' j, g' y) =
        ∑ y', core A' C' (f j, g x0) (f' j, y') :=
      Equiv.sum_comp g' (fun y' => core A' C' (f j, g x0) (f' j, y'))
    have h3 := h1.trans h2
    rw [core_sum_snd hp.factor_C, core_sum_snd hp'.factor_C] at h3
    by_contra hne
    rw [if_pos rfl, if_neg hne] at h3
    omega
  have hg'g : ∀ y, g' y = g y := by
    intro y
    have h1 : ∑ j, core A C (i0, y) (j, y) = ∑ j, core A' C' (f i0, g y) (f' j, g' y) :=
      Finset.sum_congr rfl (fun j _ => (hent i0 y j y).symm)
    have h2 : ∑ j, core A' C' (f i0, g y) (f' j, g' y) =
        ∑ j', core A' C' (f i0, g y) (j', g' y) :=
      Equiv.sum_comp f' (fun j' => core A' C' (f i0, g y) (j', g' y))
    have h3 := h1.trans h2
    rw [core_sum_fst hp.factor_A, core_sum_fst hp'.factor_A] at h3
    by_contra hne
    rw [if_pos rfl, if_neg hne] at h3
    omega
  have hent' : ∀ i x j y, core A' C' (f i, g x) (f j, g y) = core A C (i, x) (j, y) := by
    intro i x j y
    have h := hent i x j y
    rwa [hf'f j, hg'g y] at h
  have hkey : ∀ i j x y, i ≠ j → x ≠ y →
      A' (f i) (f j) * C' (g x) (g y) = A i j * C x y := by
    intro i j x y hij hxy
    have h := hent' i x j y
    rw [core_off' (g.injective.ne hxy) (f.injective.ne hij), core_off' hxy hij] at h
    exact h
  obtain ⟨ε, hε, hA, hC⟩ := eps_exists hs hp hp' f g hkey
  refine ⟨hσ, hτn, f, g, ε, E.rs none, hε, E.rs_sign none, hfg, ?_, hrsc, hrs1, hA, hC⟩
  intro i x
  rw [hτ' i x, hf'f i, hg'g x]

end Gen

end TwinHad
