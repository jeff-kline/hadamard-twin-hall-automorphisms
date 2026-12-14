import TwinHad.Case3
import TwinHad.Case5

/-! Assembly of the exclusion statements `border_not_marked` and `finite_marked` (R-03). -/

namespace TwinHad

open Finset

section Exclude

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}

/-- Four finite rows. -/
theorem bound4 (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) (hcard : Rf.card = 4)
    (h1 : (Rf.image Prod.fst).card ≠ 1) (h2 : (Rf.image Prod.snd).card ≠ 1)
    (h3 : ¬ ((Rf.image Prod.fst).card = 2 ∧ (Rf.image Prod.snd).card = 2)) :
    |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
  have hA := hp.factor_A
  have hC := hp.factor_C
  have hne : Rf.Nonempty := Finset.card_pos.mp (by omega)
  have hu0 : 0 < (Rf.image Prod.fst).card := Finset.card_pos.mpr (hne.image _)
  have hw0 : 0 < (Rf.image Prod.snd).card := Finset.card_pos.mpr (hne.image _)
  have hu4 : (Rf.image Prod.fst).card ≤ 4 := by
    have := Finset.card_image_le (s := Rf) (f := Prod.fst)
    omega
  have hw4 : (Rf.image Prod.snd).card ≤ 4 := by
    have := Finset.card_image_le (s := Rf) (f := Prod.snd)
    omega
  have pI := card_oddSet_mod Rf Prod.fst
  have bI := Finset.card_le_card (oddSet_subset Rf Prod.fst)
  have cI := two_mul_card_image_le Rf Prod.fst
  have pX := card_oddSet_mod Rf Prod.snd
  have bX := Finset.card_le_card (oddSet_subset Rf Prod.snd)
  have cX := two_mul_card_image_le Rf Prod.snd
  rw [hcard] at pI pX cI cX
  have hI : (oddSet Rf Prod.fst).card = 0 ∨ (oddSet Rf Prod.fst).card = 2 ∨
      (oddSet Rf Prod.fst).card = 4 := by omega
  have hX : (oddSet Rf Prod.snd).card = 0 ∨ (oddSet Rf Prod.snd).card = 2 ∨
      (oddSet Rf Prod.snd).card = 4 := by omega
  have unbalI : (oddSet Rf Prod.fst).card = 2 →
      |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
    intro hO
    have h5 := strip_bound_two hA Rf Prod.fst (Rf.image Prod.fst) (Finset.Subset.refl _) hO
    have hu3 : ((Rf.image Prod.fst).card : ℤ) ≤ 3 := by
      exact_mod_cast (by omega : (Rf.image Prod.fst).card ≤ 3)
    have hFA : |FA A Rf| ≤ 2 := by
      unfold FA
      linarith
    exact crude_I hs hp R Rf hRf hFA
      (by exact_mod_cast (by omega : (Rf.image Prod.fst).card + (Rf.image Prod.snd).card ≤ 7))
  have unbalX : (oddSet Rf Prod.snd).card = 2 →
      |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
    intro hO
    have h5 := strip_bound_two hC Rf Prod.snd (Rf.image Prod.snd) (Finset.Subset.refl _) hO
    have hw3 : ((Rf.image Prod.snd).card : ℤ) ≤ 3 := by
      exact_mod_cast (by omega : (Rf.image Prod.snd).card ≤ 3)
    have hFC : |FC C Rf| ≤ 2 := by
      unfold FC
      linarith
    exact crude_X hs hp R Rf hRf hFC
      (by exact_mod_cast (by omega : (Rf.image Prod.fst).card + (Rf.image Prod.snd).card ≤ 7))
  rcases hI with hI | hI | hI
  · have hOI : oddSet Rf Prod.fst = ∅ := Finset.card_eq_zero.mp hI
    rcases hX with hX | hX | hX
    · exfalso
      apply h3
      omega
    · exact unbalX hX
    · exact case4a hs hp R Rf hRf hcard (by omega) (by omega) hOI
  · exact unbalI hI
  · rcases hX with hX | hX | hX
    · have hOX : oddSet Rf Prod.snd = ∅ := Finset.card_eq_zero.mp hX
      exact case4b hs hp R Rf hRf hcard (by omega) (by omega) hOX
    · exact unbalX hX
    · exact case5 hs hp R Rf hRf hcard (by omega) (by omega)

/-- Three finite rows (border row plus three). -/
theorem bound3 (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) (hcard : Rf.card = 3) :
    |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
  have hA := hp.factor_A
  have hC := hp.factor_C
  obtain ⟨hq, hr⟩ := card_cast_pair hp
  have hne : Rf.Nonempty := Finset.card_pos.mp (by omega)
  have hu0 : 0 < (Rf.image Prod.fst).card := Finset.card_pos.mpr (hne.image _)
  have hw0 : 0 < (Rf.image Prod.snd).card := Finset.card_pos.mpr (hne.image _)
  have hu3 : (Rf.image Prod.fst).card ≤ 3 := by
    have := Finset.card_image_le (s := Rf) (f := Prod.fst)
    omega
  have hw3 : (Rf.image Prod.snd).card ≤ 3 := by
    have := Finset.card_image_le (s := Rf) (f := Prod.snd)
    omega
  by_cases hu : (Rf.image Prod.fst).card ≤ 2
  · have hO := oddSet_card_one (S := Rf) (g := Prod.fst) (by omega) hu
    have h5 := strip_bound_one hA Rf Prod.fst (Rf.image Prod.fst) (Finset.Subset.refl _) hO
    have hu2 : ((Rf.image Prod.fst).card : ℤ) ≤ 2 := by exact_mod_cast hu
    have hFA : |FA A Rf| ≤ 2 := by
      unfold FA
      linarith
    exact crude_I hs hp R Rf hRf hFA
      (by exact_mod_cast (by omega : (Rf.image Prod.fst).card + (Rf.image Prod.snd).card ≤ 7))
  by_cases hw : (Rf.image Prod.snd).card ≤ 2
  · have hO := oddSet_card_one (S := Rf) (g := Prod.snd) (by omega) hw
    have h5 := strip_bound_one hC Rf Prod.snd (Rf.image Prod.snd) (Finset.Subset.refl _) hO
    have hw2 : ((Rf.image Prod.snd).card : ℤ) ≤ 2 := by exact_mod_cast hw
    have hFC : |FC C Rf| ≤ 2 := by
      unfold FC
      linarith
    exact crude_X hs hp R Rf hRf hFC
      (by exact_mod_cast (by omega : (Rf.image Prod.fst).card + (Rf.image Prod.snd).card ≤ 7))
  have hu3' : (Rf.image Prod.fst).card = 3 := by omega
  have hw3' : (Rf.image Prod.snd).card = 3 := by omega
  have hu3c : ((Rf.image Prod.fst).card : ℤ) = 3 := by exact_mod_cast hu3'
  have hw3c : ((Rf.image Prod.snd).card : ℤ) = 3 := by exact_mod_cast hw3'
  have hinjF : Set.InjOn Prod.fst (Rf : Set (I × X)) :=
    Finset.card_image_iff.mp (by rw [hu3', hcard])
  have hinjS : Set.InjOn Prod.snd (Rf : Set (I × X)) :=
    Finset.card_image_iff.mp (by rw [hw3', hcard])
  obtain ⟨p1, p2, p3, h12, h13, h23, hRfe⟩ := Finset.card_eq_three.mp hcard
  have m1 : p1 ∈ Rf := by rw [hRfe]; simp
  have m2 : p2 ∈ Rf := by rw [hRfe]; simp
  have m3 : p3 ∈ Rf := by rw [hRfe]; simp
  have hst := strips_three hA hC Rf p1 p2 p3 hRfe (fun h => h12 (hinjF m1 m2 h))
    (fun h => h13 (hinjF m1 m3 h)) (fun h => h23 (hinjF m2 m3 h))
    (fun h => h12 (hinjS m1 m2 h)) (fun h => h13 (hinjS m1 m3 h)) (fun h => h23 (hinjS m2 m3 h))
  have hcor : |Scor A C Rf| ≤ ((Rf.image Prod.fst).card : ℤ) * (Rf.image Prod.snd).card :=
    abs_corner_le hA hC Rf _ _
  have hFAle := abs_FA_le hA Rf
  have hFCle := abs_FC_le hC Rf
  rw [hq, hu3c] at hFAle
  rw [hr, hw3c] at hFCle
  rw [hu3c, hw3c] at hcor
  have hs' : (14 : ℤ) ≤ s := by exact_mod_cast hs
  have hP : |FA A Rf| * |FC C Rf| ≤ ((s : ℤ) - 1 - 3) * ((s : ℤ) + 1 - 3) :=
    mul_le_mul hFAle hFCle (abs_nonneg _) (by linarith)
  rw [decomp_eq R Rf hRf]
  refine lt_of_le_of_lt (abs_decomp3 _ _ _ _ _) ?_
  rw [abs_one, abs_mul]
  nlinarith [hP, hst, hcor]

theorem border_not_marked_aux (hs : 14 ≤ s) (hp : IsTwinPair s A C)
    (R : Finset (Option (I × X))) (hR : R.card = 4) (hb : none ∈ R) :
    |rowProdSum (twinH A C) R| ≠ (s : ℤ) ^ 2 - 4 * s := by
  have h1 : Finset.insertNone (Finset.eraseNone R) = R := by
    rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hb]
  have hcard : (Finset.eraseNone R).card = 3 := by
    have h := Finset.card_insertNone (Finset.eraseNone R)
    rw [h1] at h
    omega
  exact (bound3 hs hp R (Finset.eraseNone R) rfl hcard).ne

theorem finite_marked_aux (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (hR : R.card = 4) (hb : none ∉ R)
    (hm : |rowProdSum (twinH A C) R| = (s : ℤ) ^ 2 - 4 * s) :
    (∃ i j x y, i ≠ j ∧ x ≠ y ∧
        R = {some (i, x), some (i, y), some (j, x), some (j, y)}) ∨
      (∃ i, ∀ a ∈ R, ∃ x, a = some (i, x)) ∨
      (∃ x, ∀ a ∈ R, ∃ i, a = some (i, x)) := by
  obtain ⟨Rf, hRf⟩ : ∃ Rf, Rf = Finset.eraseNone R := ⟨_, rfl⟩
  have hmap : Rf.map Function.Embedding.some = R := by
    rw [hRf, Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hb]
  have hcard : Rf.card = 4 := by
    have h := Finset.card_map (s := Rf) Function.Embedding.some
    rw [hmap] at h
    omega
  have hmem : ∀ p : I × X, some p ∈ R ↔ p ∈ Rf := by
    intro p
    rw [hRf]
    exact Finset.mem_eraseNone.symm
  by_cases hU1 : (Rf.image Prod.fst).card = 1
  · right
    left
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hU1
    refine ⟨i, ?_⟩
    intro a ha
    rcases a with _ | ⟨i0, x0⟩
    · exact absurd ha hb
    · have hp' : (i0, x0) ∈ Rf := (hmem _).mp ha
      have h : i0 ∈ Rf.image Prod.fst := Finset.mem_image_of_mem Prod.fst hp'
      rw [hi, Finset.mem_singleton] at h
      subst h
      exact ⟨x0, rfl⟩
  by_cases hW1 : (Rf.image Prod.snd).card = 1
  · right
    right
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hW1
    refine ⟨x, ?_⟩
    intro a ha
    rcases a with _ | ⟨i0, x0⟩
    · exact absurd ha hb
    · have hp' : (i0, x0) ∈ Rf := (hmem _).mp ha
      have h : x0 ∈ Rf.image Prod.snd := Finset.mem_image_of_mem Prod.snd hp'
      rw [hx, Finset.mem_singleton] at h
      subst h
      exact ⟨i0, rfl⟩
  by_cases hrect : (Rf.image Prod.fst).card = 2 ∧ (Rf.image Prod.snd).card = 2
  · left
    obtain ⟨i, j, hij, hUe⟩ := Finset.card_eq_two.mp hrect.1
    obtain ⟨x, y, hxy, hWe⟩ := Finset.card_eq_two.mp hrect.2
    refine ⟨i, j, x, y, hij, hxy, ?_⟩
    have hsub : Rf ⊆ (Rf.image Prod.fst) ×ˢ (Rf.image Prod.snd) := fun p hp' =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp', Finset.mem_image_of_mem _ hp'⟩
    have hcp : ((Rf.image Prod.fst) ×ˢ (Rf.image Prod.snd)).card ≤ Rf.card := by
      rw [Finset.card_product, hrect.1, hrect.2, hcard]
    have heq := Finset.eq_of_subset_of_card_le hsub hcp
    ext a
    rcases a with _ | ⟨i0, x0⟩
    · constructor
      · intro h
        exact absurd h hb
      · intro h
        simp at h
    · rw [hmem, heq, Finset.mem_product, hUe, hWe]
      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq]
      tauto
  exfalso
  have hlt := bound4 hs hp R Rf hRf hcard hU1 hW1 hrect
  exact absurd hm hlt.ne

end Exclude

end TwinHad
