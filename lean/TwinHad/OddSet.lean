import TwinHad.Factor

/-! Odd-multiplicity index sets of a finite set of rows, and the strip bounds built on them (R-03). -/

namespace TwinHad

open Finset

section OddSet

variable {α ι : Type*} [DecidableEq ι]

/-- Indices `i` in the image of `g` whose fibre `{a ∈ S | g a = i}` has odd size. -/
def oddSet (S : Finset α) (g : α → ι) : Finset ι :=
  (S.image g).filter (fun i => Odd (S.filter (fun a => g a = i)).card)

theorem oddSet_subset (S : Finset α) (g : α → ι) : oddSet S g ⊆ S.image g :=
  Finset.filter_subset _ _

theorem fiber_card_pos {S : Finset α} {g : α → ι} {i : ι} (hi : i ∈ S.image g) :
    1 ≤ (S.filter (fun a => g a = i)).card := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩

theorem prod_oddSet {M : Matrix ι ι ℤ} (hM : ∀ x y, x ≠ y → M x y = 1 ∨ M x y = -1)
    (S : Finset α) (g : α → ι) (z : ι) (hz : ∀ a ∈ S, g a ≠ z) :
    ∏ a ∈ S, M (g a) z = ∏ x ∈ oddSet S g, M x z := by
  have hne : ∀ i ∈ S.image g, i ≠ z := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact hz a ha
  rw [Finset.prod_comp (fun x => M x z) g]
  unfold oddSet
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  by_cases ho : Odd (S.filter (fun a => g a = i)).card
  · rw [if_pos ho]
    rcases hM i z (hne i hi) with h | h <;> rw [h]
    · exact one_pow _
    · exact ho.neg_one_pow
  · rw [if_neg ho]
    have he : Even (S.filter (fun a => g a = i)).card := Nat.not_odd_iff_even.mp ho
    rcases hM i z (hne i hi) with h | h <;> rw [h]
    · exact one_pow _
    · exact he.neg_one_pow

theorem card_oddSet_eq (S : Finset α) (g : α → ι) :
    (oddSet S g).card = ∑ i ∈ S.image g, if Odd (S.filter (fun a => g a = i)).card then 1 else 0 := by
  unfold oddSet
  exact Finset.card_filter _ _

theorem card_oddSet_mod (S : Finset α) (g : α → ι) :
    (oddSet S g).card % 2 = S.card % 2 := by
  have h1 := Finset.card_eq_sum_card_image g S
  have h2 : ∀ i ∈ S.image g, (S.filter (fun a => g a = i)).card % 2 =
      if Odd (S.filter (fun a => g a = i)).card then 1 else 0 := by
    intro i _
    by_cases ho : Odd (S.filter (fun a => g a = i)).card
    · rw [if_pos ho]; exact Nat.odd_iff.mp ho
    · rw [if_neg ho]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
  have h3 : S.card % 2 = (∑ i ∈ S.image g, (S.filter (fun a => g a = i)).card % 2) % 2 := by
    conv_lhs => rw [h1]
    exact Finset.sum_nat_mod _ _ _
  rw [card_oddSet_eq, h3, Finset.sum_congr rfl h2]

theorem two_mul_card_image_le (S : Finset α) (g : α → ι) :
    2 * (S.image g).card ≤ S.card + (oddSet S g).card := by
  have h1 := Finset.card_eq_sum_card_image g S
  have h3 := card_oddSet_eq S g
  have h4 : ∑ i ∈ S.image g, (2 : ℕ) ≤ ∑ i ∈ S.image g, ((S.filter (fun a => g a = i)).card +
      if Odd (S.filter (fun a => g a = i)).card then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    have hp := fiber_card_pos hi
    by_cases ho : Odd (S.filter (fun a => g a = i)).card
    · rw [if_pos ho]; omega
    · rw [if_neg ho]
      have he := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
      omega
  have h5 : ∑ i ∈ S.image g, (2 : ℕ) = (S.image g).card * 2 :=
    Finset.sum_const_nat (fun _ _ => rfl)
  rw [Finset.sum_add_distrib, ← h1, ← h3, h5] at h4
  omega

theorem fiber_card_of_injOn {S : Finset α} {g : α → ι} (h : Set.InjOn g S) {i : ι}
    (hi : i ∈ S.image g) : (S.filter (fun a => g a = i)).card = 1 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  have : S.filter (fun b => g b = g a) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hgb⟩
      exact h hb ha hgb
    · rintro rfl
      exact ⟨ha, rfl⟩
  rw [this]
  exact Finset.card_singleton a

theorem oddSet_of_injOn (S : Finset α) (g : α → ι) (h : Set.InjOn g S) :
    oddSet S g = S.image g := by
  unfold oddSet
  apply Finset.filter_true_of_mem
  intro i hi
  rw [fiber_card_of_injOn h hi]
  exact odd_one

theorem card_filter_ne_of_injOn {S : Finset α} {g : α → ι} (h : Set.InjOn g S) {k : ι}
    (hk : k ∈ S.image g) : (S.filter (fun a => ¬ g a = k)).card + 1 = S.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun a => g a = k)
  rw [fiber_card_of_injOn h hk] at h1
  omega

theorem oddSet_card_one {S : Finset α} {g : α → ι} (h3 : S.card % 2 = 1)
    (h2 : (S.image g).card ≤ 2) : (oddSet S g).card = 1 := by
  have a1 := card_oddSet_mod S g
  have a2 := Finset.card_le_card (oddSet_subset S g)
  omega

theorem oddSet_card_two_of_injOn {S : Finset α} {g : α → ι} (h : Set.InjOn g S)
    (h2 : S.card = 2) : (oddSet S g).card = 2 := by
  rw [oddSet_of_injOn S g h, Finset.card_image_of_injOn h, h2]

theorem filter_ne_card_two {S : Finset α} {g : α → ι} (hS : S.card = 4)
    (hU : (S.image g).card = 2) (hO : oddSet S g = ∅) {k : ι} (hk : k ∈ S.image g) :
    (S.filter (fun a => ¬ g a = k)).card = 2 := by
  have hev : ∀ i ∈ S.image g, Even (S.filter (fun a => g a = i)).card := by
    intro i hi
    by_contra hne
    have hodd : Odd (S.filter (fun a => g a = i)).card := Nat.not_even_iff_odd.mp hne
    have : i ∈ oddSet S g := Finset.mem_filter.mpr ⟨hi, hodd⟩
    rw [hO] at this
    simp at this
  obtain ⟨k', hk', hkk'⟩ : ∃ k' ∈ S.image g, k' ≠ k := by
    by_contra hcon
    push_neg at hcon
    have hsub : S.image g ⊆ {k} := fun i hi => Finset.mem_singleton.mpr (hcon i hi)
    have := Finset.card_le_card hsub
    simp at this
    omega
  have c1 := Finset.card_filter_add_card_filter_not (s := S) (fun a => g a = k)
  have c2 : (S.filter (fun a => g a = k')).card ≤ (S.filter (fun a => ¬ g a = k)).card := by
    apply Finset.card_le_card
    intro a ha
    have h' := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨h'.1, fun h => hkk' (h'.2.symm.trans h)⟩
  have p1 := fiber_card_pos hk
  have p2 := fiber_card_pos hk'
  have e1 := Nat.even_iff.mp (hev k hk)
  have e2 := Nat.even_iff.mp (hev k' hk')
  omega

end OddSet

section Strip

variable {α ι : Type*} [DecidableEq ι] [Fintype ι] {M : Matrix ι ι ℤ}

theorem strip_bound_one (hM : IsTwinFactor M) (S : Finset α) (g : α → ι) (W : Finset ι)
    (hW : S.image g ⊆ W) (h1 : (oddSet S g).card = 1) :
    |∑ z ∈ Wᶜ, ∏ a ∈ S, M (g a) z| ≤ (W.card : ℤ) - 1 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  have hxW : x ∈ W := hW (oddSet_subset S g (by rw [hx]; exact Finset.mem_singleton_self x))
  have hterm : ∀ z ∈ Wᶜ, ∏ a ∈ S, M (g a) z = M x z := by
    intro z hz
    have hne : ∀ a ∈ S, g a ≠ z := fun a ha e =>
      (Finset.mem_compl.mp hz) (e ▸ hW (Finset.mem_image_of_mem g ha))
    rw [prod_oddSet hM.offdiag S g z hne, hx, Finset.prod_singleton]
  rw [Finset.sum_congr rfl hterm]
  exact hM.abs_sum_compl_row hxW

theorem strip_bound_two (hM : IsTwinFactor M) (S : Finset α) (g : α → ι) (W : Finset ι)
    (hW : S.image g ⊆ W) (h2 : (oddSet S g).card = 2) :
    |∑ z ∈ Wᶜ, ∏ a ∈ S, M (g a) z| ≤ (W.card : ℤ) - 1 := by
  obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp h2
  have hxW : x ∈ W := hW (oddSet_subset S g (by rw [hxy']; simp))
  have hyW : y ∈ W := hW (oddSet_subset S g (by rw [hxy']; simp))
  have hterm : ∀ z ∈ Wᶜ, ∏ a ∈ S, M (g a) z = M x z * M y z := by
    intro z hz
    have hne : ∀ a ∈ S, g a ≠ z := fun a ha e =>
      (Finset.mem_compl.mp hz) (e ▸ hW (Finset.mem_image_of_mem g ha))
    rw [prod_oddSet hM.offdiag S g z hne, hxy', Finset.prod_pair hxy]
  rw [Finset.sum_congr rfl hterm]
  exact hM.abs_sum_compl_gram hxW hyW hxy

/-- If both coordinates are injective on `Rf` and `W = image g Rf` has the four-row bound `he`,
removing the row `a` (the rows whose `h`-coordinate differs from that of `a`) leaves the
`W.erase (g a)` product. -/
theorem strip_four {κ : Type*} [DecidableEq α] [DecidableEq κ]
    (Rf : Finset α) (g : α → ι) (h : α → κ) (hg : Set.InjOn g Rf) (hh : Set.InjOn h Rf) (e : ℕ)
    (he : ∀ t₀ ∈ Rf.image g, |∑ z ∈ (Rf.image g)ᶜ, ∏ t ∈ (Rf.image g).erase t₀, M t z| ≤
      |∑ z ∈ (Rf.image g).erase t₀, M t₀ z| + 2 * (e : ℤ))
    (a : α) (ha : a ∈ Rf) :
    |∑ z ∈ (Rf.image g)ᶜ, ∏ b ∈ Rf.filter (fun b => ¬ h b = h a), M (g b) z| ≤
      |∑ z ∈ (Rf.image g).erase (g a), M (g a) z| + 2 * (e : ℤ) := by
  have hfil : Rf.filter (fun b => ¬ h b = h a) = Rf.erase a := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hb, hne⟩
      exact ⟨fun hba => hne (congrArg h hba), hb⟩
    · rintro ⟨hne, hb⟩
      exact ⟨hb, fun hba => hne (hh hb ha hba)⟩
  have himg : (Rf.erase a).image g = (Rf.image g).erase (g a) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨b, ⟨hbne, hb⟩, rfl⟩
      exact ⟨fun hgb => hbne (hg hb ha hgb), b, hb, rfl⟩
    · rintro ⟨htne, b, hb, rfl⟩
      exact ⟨b, ⟨fun hba => htne (congrArg g hba), hb⟩, rfl⟩
  have hinj' : Set.InjOn g (Rf.erase a : Finset α) :=
    hg.mono (Finset.coe_subset.mpr (Finset.erase_subset a Rf))
  have hterm : ∀ z ∈ (Rf.image g)ᶜ, ∏ b ∈ Rf.filter (fun b => ¬ h b = h a), M (g b) z =
      ∏ t ∈ (Rf.image g).erase (g a), M t z := by
    intro z _
    rw [hfil, ← himg, Finset.prod_image hinj']
  rw [Finset.sum_congr rfl hterm]
  exact he (g a) (Finset.mem_image_of_mem g ha)

theorem abs_row_erase_le (hM : IsTwinFactor M) (W : Finset ι) (hW : W.card = 4) (t : ι)
    (ht : t ∈ W) : |∑ z ∈ W.erase t, M t z| ≤ 3 := by
  have h1 := Finset.abs_sum_le_sum_abs (fun z => M t z) (W.erase t)
  have h2 : ∑ z ∈ W.erase t, |M t z| ≤ ∑ z ∈ W.erase t, (1 : ℤ) :=
    Finset.sum_le_sum (fun z _ => hM.abs_le_one t z)
  have h3 : ∑ z ∈ W.erase t, (1 : ℤ) = 3 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem ht, hW]
    simp
  linarith

/-- Gram sum off a three-element set `{x1, x2, x3}`. -/
theorem gram_compl3 (hM : IsTwinFactor M) {x1 x2 x3 : ι} (y12 : x1 ≠ x2) (y13 : x1 ≠ x3)
    (y23 : x2 ≠ x3) (W0 : Finset ι) (hW0 : ∀ z, z ∈ W0 ↔ (z = x1 ∨ z = x2 ∨ z = x3)) :
    ∑ z ∈ W0ᶜ, M x2 z * M x3 z = -1 - M x2 x1 * M x3 x1 := by
  have h0 := Finset.sum_add_sum_compl W0 (fun z => M x2 z * M x3 z)
  have h1 := hM.gram x2 x3 y23
  have hW : W0 = {x1, x2, x3} := by
    ext z
    simp only [hW0, Finset.mem_insert, Finset.mem_singleton]
  have h2 : ∑ z ∈ W0, M x2 z * M x3 z = M x2 x1 * M x3 x1 := by
    have n1 : x1 ∉ ({x2, x3} : Finset ι) := by simp [y12, y13]
    rw [hW, Finset.sum_insert n1, Finset.sum_pair y23, hM.diag x2, hM.diag x3]
    ring
  linarith

end Strip

end TwinHad
