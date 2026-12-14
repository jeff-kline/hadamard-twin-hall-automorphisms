import TwinHad.CasePairs

/-! Four distinct indices on both coordinates (R-03). -/

namespace TwinHad

open Finset

theorem tour4_int (x12 x13 x14 x23 x24 x34 : ℤ) (h12 : x12 = 1 ∨ x12 = -1)
    (h13 : x13 = 1 ∨ x13 = -1) (h14 : x14 = 1 ∨ x14 = -1) (h23 : x23 = 1 ∨ x23 = -1)
    (h24 : x24 = 1 ∨ x24 = -1) (h34 : x34 = 1 ∨ x34 = -1) :
    |0 + x12 + x13 + x14| + |-x12 + 0 + x23 + x24| + |-x13 + -x23 + 0 + x34| +
      |-x14 + -x24 + -x34 + 0| ≤ 10 := by
  rcases h12 with rfl | rfl <;> rcases h13 with rfl | rfl <;> rcases h14 with rfl | rfl <;>
    rcases h23 with rfl | rfl <;> rcases h24 with rfl | rfl <;> rcases h34 with rfl | rfl <;>
    first | decide | norm_num

/-- A skew `±1` tournament on four vertices: the absolute row sums total at most `10`. -/
theorem tournament4 {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hoff : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1) (hdiag : ∀ i, M i i = 0)
    (hskew : ∀ i j, M j i = -M i j) (W : Finset ι) (hW : W.card = 4) :
    ∑ t ∈ W, |∑ z ∈ W.erase t, M t z| ≤ 10 := by
  have e : ∀ t, ∑ z ∈ W.erase t, M t z = ∑ z ∈ W, M t z :=
    fun t => Finset.sum_erase W (hdiag t)
  simp only [e]
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hW
  have sum4 : ∀ f : ι → ℤ, ∑ z ∈ ({a, b, c, d} : Finset ι), f z = f a + f b + f c + f d := by
    intro f
    have m1 : a ∉ ({b, c, d} : Finset ι) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac, had⟩
    have m2 : b ∉ ({c, d} : Finset ι) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hbc, hbd⟩
    rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_pair hcd]
    ring
  simp only [sum4, hdiag, hskew a b, hskew a c, hskew a d, hskew b c, hskew b d, hskew c d]
  exact tour4_int (M a b) (M a c) (M a d) (M b c) (M b d) (M c d) (hoff a b hab) (hoff a c hac)
    (hoff a d had) (hoff b c hbc) (hoff b d hbd) (hoff c d hcd)

theorem key_ineq (u v d e : ℤ) (hd : 0 ≤ d) (he : 0 ≤ e) (h1 : 2 * d ≤ u) (h2 : 2 * e ≤ v)
    (hu : 8 ≤ u) (hv : 8 ≤ v) : (u - 2 * d) * (v - 2 * e) + 8 * d + 8 * e ≤ u * v := by
  have h3 : 2 * e * (2 * d) ≤ 2 * e * u := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : 2 * d * (2 * e) ≤ 2 * d * v := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : 0 ≤ d * (v - 8) := mul_nonneg hd (by linarith)
  have h6 : 0 ≤ e * (u - 8) := mul_nonneg he (by linarith)
  nlinarith

section Case5

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}

theorem case5 (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) (hcard : Rf.card = 4)
    (hU : (Rf.image Prod.fst).card = 4) (hW : (Rf.image Prod.snd).card = 4) :
    |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
  have hA := hp.factor_A
  have hC := hp.factor_C
  obtain ⟨hq, hr⟩ := card_cast_pair hp
  have hs' : (14 : ℤ) ≤ s := by exact_mod_cast hs
  have hinjF : Set.InjOn Prod.fst (Rf : Set (I × X)) :=
    Finset.card_image_iff.mp (by rw [hU, hcard])
  have hinjS : Set.InjOn Prod.snd (Rf : Set (I × X)) :=
    Finset.card_image_iff.mp (by rw [hW, hcard])
  have h4U : ((Rf.image Prod.fst).card : ℤ) = 4 := by exact_mod_cast hU
  have h4W : ((Rf.image Prod.snd).card : ℤ) = 4 := by exact_mod_cast hW
  have h4R : (Rf.card : ℤ) = 4 := by exact_mod_cast hcard
  obtain ⟨d, hd1, hd2⟩ := hA.four_row (Rf.image Prod.fst)
  obtain ⟨e, he1, he2⟩ := hC.four_row (Rf.image Prod.snd)
  have hFAeq : |FA A Rf| = (s : ℤ) - 5 - 2 * d := by
    have h : FA A Rf = ∑ k ∈ (Rf.image Prod.fst)ᶜ, ∏ t ∈ Rf.image Prod.fst, A t k := by
      unfold FA
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.prod_image hinjF]
    rw [h, hd1, h4U, hq]
    ring
  have hFCeq : |FC C Rf| = (s : ℤ) - 3 - 2 * e := by
    have h : FC C Rf = ∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ t ∈ Rf.image Prod.snd, C t z := by
      unfold FC
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.prod_image hinjS]
    rw [h, he1, h4W, hr]
    ring
  have hSFa : ∀ a ∈ Rf, |SF C Rf a.1| ≤
      |∑ z ∈ (Rf.image Prod.snd).erase a.2, C a.2 z| + 2 * (e : ℤ) :=
    fun a ha => strip_four Rf Prod.snd Prod.fst hinjS hinjF e he2 a ha
  have hSSa : ∀ a ∈ Rf, |SS A Rf a.2| ≤
      |∑ y ∈ (Rf.image Prod.fst).erase a.1, A a.1 y| + 2 * (d : ℤ) :=
    fun a ha => strip_four Rf Prod.fst Prod.snd hinjF hinjS d hd2 a ha
  have hsumF : ∑ k ∈ Rf.image Prod.fst, |SF C Rf k| ≤ 12 + 8 * (e : ℤ) := by
    rw [Finset.sum_image hinjF]
    have h1 : ∀ a ∈ Rf, |SF C Rf a.1| ≤ 3 + 2 * (e : ℤ) := by
      intro a ha
      have hT3 := abs_row_erase_le hC (Rf.image Prod.snd) hW a.2
        (Finset.mem_image_of_mem _ ha)
      have hh := hSFa a ha
      linarith
    have h2 := sum_le_card_mul Rf (fun a => |SF C Rf a.1|) (3 + 2 * (e : ℤ)) h1
    rw [h4R] at h2
    linarith
  have hsumS : ∑ z ∈ Rf.image Prod.snd, |SS A Rf z| ≤ 12 + 8 * (d : ℤ) := by
    rw [Finset.sum_image hinjS]
    have h1 : ∀ a ∈ Rf, |SS A Rf a.2| ≤ 3 + 2 * (d : ℤ) := by
      intro a ha
      have hT3 := abs_row_erase_le hA (Rf.image Prod.fst) hU a.1
        (Finset.mem_image_of_mem _ ha)
      have hh := hSSa a ha
      linarith
    have h2 := sum_le_card_mul Rf (fun a => |SS A Rf a.2|) (3 + 2 * (d : ℤ)) h1
    rw [h4R] at h2
    linarith
  have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg _
  have he0 : (0 : ℤ) ≤ e := Nat.cast_nonneg _
  have hFA0 : 0 ≤ |FA A Rf| := abs_nonneg _
  have hFC0 : 0 ≤ |FC C Rf| := abs_nonneg _
  rw [hFAeq] at hFA0
  rw [hFCeq] at hFC0
  by_cases hs14 : s = 14
  · have hs14' : (s : ℤ) = 14 := by exact_mod_cast hs14
    have hskew : ∀ x y, C y x = -C x y := by
      intro x y
      exact hC.skew (by have := hp.card_X; omega) x y
    have hT := tournament4 hC.offdiag hC.diag hskew (Rf.image Prod.snd) hW
    have hsumF' : ∑ k ∈ Rf.image Prod.fst, |SF C Rf k| ≤
        ∑ t ∈ Rf.image Prod.snd, |∑ z ∈ (Rf.image Prod.snd).erase t, C t z| + 8 * (e : ℤ) := by
      rw [Finset.sum_image hinjF]
      calc ∑ a ∈ Rf, |SF C Rf a.1|
          ≤ ∑ a ∈ Rf, (|∑ z ∈ (Rf.image Prod.snd).erase a.2, C a.2 z| + 2 * (e : ℤ)) :=
            Finset.sum_le_sum hSFa
        _ = ∑ a ∈ Rf, |∑ z ∈ (Rf.image Prod.snd).erase a.2, C a.2 z| +
              ∑ a ∈ Rf, 2 * (e : ℤ) := Finset.sum_add_distrib
        _ = ∑ t ∈ Rf.image Prod.snd, |∑ z ∈ (Rf.image Prod.snd).erase t, C t z| +
              8 * (e : ℤ) := by
            rw [Finset.sum_image hinjS, Finset.sum_const, hcard, nsmul_eq_mul]
            push_cast
            ring
    have hdec := decomp_bound hA hC R Rf hRf
    rw [h4U, h4W, hFAeq, hFCeq] at hdec
    have hk := key_ineq ((s : ℤ) - 5) ((s : ℤ) - 3) d e hd0 he0 (by linarith) (by linarith)
      (by linarith) (by linarith)
    have hs2 : (s : ℤ) ^ 2 = 196 := by rw [hs14']; norm_num
    nlinarith [hdec, hk, hsumF', hsumS, hT, hs14', hs2]
  · have hs16 : 16 ≤ s := by
      obtain ⟨m, hm⟩ := hp.even
      omega
    have hs16' : (16 : ℤ) ≤ s := by exact_mod_cast hs16
    have hdec := decomp_bound hA hC R Rf hRf
    rw [h4U, h4W, hFAeq, hFCeq] at hdec
    have hk := key_ineq ((s : ℤ) - 5) ((s : ℤ) - 3) d e hd0 he0 (by linarith) (by linarith)
      (by linarith) (by linarith)
    nlinarith [hdec, hk, hsumF, hsumS]

end Case5

end TwinHad
