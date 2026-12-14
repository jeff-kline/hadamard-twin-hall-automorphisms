import TwinHad.Bounds

/-! Crude (unbalanced) cases and the two "pairs" cases (22 against 1111) of R-03. -/

namespace TwinHad

open Finset

section Cases

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}

theorem card_cast_pair (hp : IsTwinPair s A C) :
    (Fintype.card I : ℤ) = s - 1 ∧ (Fintype.card X : ℤ) = s + 1 := by
  have h1 := hp.card_I
  have h2 := hp.card_X
  constructor <;> omega

theorem crude_I (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) (hFA : |FA A Rf| ≤ 2)
    (huw : ((Rf.image Prod.fst).card : ℤ) + (Rf.image Prod.snd).card ≤ 7) :
    |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
  obtain ⟨hq, hr⟩ := card_cast_pair hp
  have h0 := crude_total hp.factor_A hp.factor_C R Rf hRf (by rw [hq, hr]; linarith)
  have hFC := abs_FC_le hp.factor_C Rf
  have hw0 : (0 : ℤ) ≤ (Rf.image Prod.snd).card := Nat.cast_nonneg _
  have hFC' : |FC C Rf| ≤ (s : ℤ) + 1 := by rw [hr] at hFC; linarith
  have hP : |FA A Rf| * |FC C Rf| ≤ 2 * ((s : ℤ) + 1) :=
    mul_le_mul hFA hFC' (abs_nonneg _) (by norm_num)
  rw [hr] at h0
  exact crude_arith hs (by linarith) hP huw

theorem crude_X (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) (hFC : |FC C Rf| ≤ 2)
    (huw : ((Rf.image Prod.fst).card : ℤ) + (Rf.image Prod.snd).card ≤ 7) :
    |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
  obtain ⟨hq, hr⟩ := card_cast_pair hp
  have h0 := crude_total hp.factor_A hp.factor_C R Rf hRf (by rw [hq, hr]; linarith)
  have hFA := abs_FA_le hp.factor_A Rf
  have hu0 : (0 : ℤ) ≤ (Rf.image Prod.fst).card := Nat.cast_nonneg _
  have hFA' : |FA A Rf| ≤ (s : ℤ) + 1 := by rw [hq] at hFA; linarith
  have hP0 : |FA A Rf| * |FC C Rf| ≤ ((s : ℤ) + 1) * 2 :=
    mul_le_mul hFA' hFC (abs_nonneg _) (by linarith)
  have hP : |FA A Rf| * |FC C Rf| ≤ 2 * ((s : ℤ) + 1) := by linarith
  rw [hr] at h0
  exact crude_arith hs (by linarith) hP huw

/-- Four explicit rows `a b c d` for the pattern 22 on the first coordinate, 1111 on the second. -/
theorem explicit_pairs {S : Finset (I × X)} (hS : S.card = 4) (hU : (S.image Prod.fst).card = 2)
    (hW : (S.image Prod.snd).card = 4) (hO : oddSet S Prod.fst = ∅) :
    ∃ (a b c d : I × X) (i j : I), i ≠ j ∧ a.1 = i ∧ b.1 = i ∧ c.1 = j ∧ d.1 = j ∧
      a.2 ≠ b.2 ∧ a.2 ≠ c.2 ∧ a.2 ≠ d.2 ∧ b.2 ≠ c.2 ∧ b.2 ≠ d.2 ∧ c.2 ≠ d.2 ∧
      S = {a, b, c, d} ∧ S.image Prod.fst = {i, j} := by
  have hinj : Set.InjOn Prod.snd (S : Set (I × X)) :=
    Finset.card_image_iff.mp (by rw [hW, hS])
  obtain ⟨i, j, hij, hUe⟩ := Finset.card_eq_two.mp hU
  have hi : i ∈ S.image Prod.fst := by rw [hUe]; simp
  have hj : j ∈ S.image Prod.fst := by rw [hUe]; simp
  have hfst : ∀ p ∈ S, p.1 = i ∨ p.1 = j := by
    intro p hp
    have h := Finset.mem_image_of_mem Prod.fst hp
    rw [hUe] at h
    simpa using h
  have c1 := filter_ne_card_two hS hU hO hj
  have c2 := filter_ne_card_two hS hU hO hi
  obtain ⟨a, b, hab, hFi⟩ := Finset.card_eq_two.mp c1
  obtain ⟨c, d, hcd, hFj⟩ := Finset.card_eq_two.mp c2
  have ha := Finset.mem_filter.mp (show a ∈ S.filter (fun p => ¬ p.1 = j) by rw [hFi]; simp)
  have hb := Finset.mem_filter.mp (show b ∈ S.filter (fun p => ¬ p.1 = j) by rw [hFi]; simp)
  have hc := Finset.mem_filter.mp (show c ∈ S.filter (fun p => ¬ p.1 = i) by rw [hFj]; simp)
  have hd := Finset.mem_filter.mp (show d ∈ S.filter (fun p => ¬ p.1 = i) by rw [hFj]; simp)
  have ha1 : a.1 = i := (hfst a ha.1).resolve_right ha.2
  have hb1 : b.1 = i := (hfst b hb.1).resolve_right hb.2
  have hc1 : c.1 = j := (hfst c hc.1).resolve_left hc.2
  have hd1 : d.1 = j := (hfst d hd.1).resolve_left hd.2
  have hx : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 ≠ q.2 := fun p hp q hq hne h => hne (hinj hp hq h)
  have hS' : S = {a, b, c, d} := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      rcases hfst p hp with h | h
      · have hm : p ∈ S.filter (fun q => ¬ q.1 = j) :=
          Finset.mem_filter.mpr ⟨hp, by rw [h]; exact hij⟩
        rw [hFi] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        tauto
      · have hm : p ∈ S.filter (fun q => ¬ q.1 = i) :=
          Finset.mem_filter.mpr ⟨hp, by rw [h]; exact fun e => hij e.symm⟩
        rw [hFj] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact ha.1
      · exact hb.1
      · exact hc.1
      · exact hd.1
  refine ⟨a, b, c, d, i, j, hij, ha1, hb1, hc1, hd1, hx a ha.1 b hb.1 hab, ?_, ?_, ?_, ?_,
    hx c hc.1 d hd.1 hcd, hS', hUe⟩
  · exact hx a ha.1 c hc.1 (fun h => hij (ha1.symm.trans ((congrArg Prod.fst h).trans hc1)))
  · exact hx a ha.1 d hd.1 (fun h => hij (ha1.symm.trans ((congrArg Prod.fst h).trans hd1)))
  · exact hx b hb.1 c hc.1 (fun h => hij (hb1.symm.trans ((congrArg Prod.fst h).trans hc1)))
  · exact hx b hb.1 d hd.1 (fun h => hij (hb1.symm.trans ((congrArg Prod.fst h).trans hd1)))

/-- Corner cancellation for the pattern 22 / 1111 when the second factor is skew. -/
theorem corner4a (hA : IsTwinFactor A) (hC : IsTwinFactor C) (hskew : ∀ x y, C y x = -C x y)
    {a b c d : I × X} {i j : I} (hij : i ≠ j) (ha1 : a.1 = i) (hb1 : b.1 = i) (hc1 : c.1 = j)
    (hd1 : d.1 = j) (hab : a.2 ≠ b.2) (hac : a.2 ≠ c.2) (had : a.2 ≠ d.2) (hbc : b.2 ≠ c.2)
    (hbd : b.2 ≠ d.2) (hcd : c.2 ≠ d.2) (Rf : Finset (I × X)) (hRf : Rf = {a, b, c, d})
    (hUe : Rf.image Prod.fst = {i, j}) :
    |Scor A C Rf| ≤ 4 := by
  have hWe : Rf.image Prod.snd = {a.2, b.2, c.2, d.2} := by
    rw [hRf]
    simp only [Finset.image_insert, Finset.image_singleton]
  have n1 : a ∉ ({b, c, d} : Finset (I × X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hab (congrArg Prod.snd h), fun h => hac (congrArg Prod.snd h),
      fun h => had (congrArg Prod.snd h)⟩
  have n2 : b ∉ ({c, d} : Finset (I × X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hbc (congrArg Prod.snd h), fun h => hbd (congrArg Prod.snd h)⟩
  have n3 : c ≠ d := fun h => hcd (congrArg Prod.snd h)
  have hnm : ∀ k z, ∏ x ∈ Rf, core A C x (k, z) =
      core A C a (k, z) * (core A C b (k, z) * (core A C c (k, z) * core A C d (k, z))) := by
    intro k z
    rw [hRf, Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_pair n3]
  have hW4 : ∀ f : X → ℤ, ∑ z ∈ ({a.2, b.2, c.2, d.2} : Finset X), f z =
      f a.2 + f b.2 + f c.2 + f d.2 := by
    intro f
    have m1 : a.2 ∉ ({b.2, c.2, d.2} : Finset X) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac, had⟩
    have m2 : b.2 ∉ ({c.2, d.2} : Finset X) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hbc, hbd⟩
    rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_pair hcd]
    ring
  have haj : a.1 ≠ j := by rw [ha1]; exact hij
  have hbj : b.1 ≠ j := by rw [hb1]; exact hij
  have hci : c.1 ≠ i := by rw [hc1]; exact fun e => hij e.symm
  have hdi : d.1 ≠ i := by rw [hd1]; exact fun e => hij e.symm
  -- the four entries that cancel in pairs
  have e_ja : ∏ x ∈ Rf, core A C x (j, a.2) = A b.1 j * C b.2 a.2 := by
    have c1 : core A C a (j, a.2) = 1 := core_sameX rfl
    have c2 : core A C b (j, a.2) = A b.1 j * C b.2 a.2 := core_off (Ne.symm hab) hbj
    have c3 : core A C c (j, a.2) = -1 := core_sameI (Ne.symm hac) hc1
    have c4 : core A C d (j, a.2) = -1 := core_sameI (Ne.symm had) hd1
    rw [hnm, c1, c2, c3, c4]
    ring
  have e_jb : ∏ x ∈ Rf, core A C x (j, b.2) = A a.1 j * C a.2 b.2 := by
    have c1 : core A C a (j, b.2) = A a.1 j * C a.2 b.2 := core_off hab haj
    have c2 : core A C b (j, b.2) = 1 := core_sameX rfl
    have c3 : core A C c (j, b.2) = -1 := core_sameI (Ne.symm hbc) hc1
    have c4 : core A C d (j, b.2) = -1 := core_sameI (Ne.symm hbd) hd1
    rw [hnm, c1, c2, c3, c4]
    ring
  have e_ic : ∏ x ∈ Rf, core A C x (i, c.2) = A d.1 i * C d.2 c.2 := by
    have c1 : core A C a (i, c.2) = -1 := core_sameI hac ha1
    have c2 : core A C b (i, c.2) = -1 := core_sameI hbc hb1
    have c3 : core A C c (i, c.2) = 1 := core_sameX rfl
    have c4 : core A C d (i, c.2) = A d.1 i * C d.2 c.2 := core_off (Ne.symm hcd) hdi
    rw [hnm, c1, c2, c3, c4]
    ring
  have e_id : ∏ x ∈ Rf, core A C x (i, d.2) = A c.1 i * C c.2 d.2 := by
    have c1 : core A C a (i, d.2) = -1 := core_sameI had ha1
    have c2 : core A C b (i, d.2) = -1 := core_sameI hbd hb1
    have c3 : core A C c (i, d.2) = A c.1 i * C c.2 d.2 := core_off hcd hci
    have c4 : core A C d (i, d.2) = 1 := core_sameX rfl
    rw [hnm, c1, c2, c3, c4]
    ring
  have z1 : ∏ x ∈ Rf, core A C x (j, a.2) + ∏ x ∈ Rf, core A C x (j, b.2) = 0 := by
    rw [e_ja, e_jb, ha1, hb1, hskew a.2 b.2]
    ring
  have z2 : ∏ x ∈ Rf, core A C x (i, c.2) + ∏ x ∈ Rf, core A C x (i, d.2) = 0 := by
    rw [e_ic, e_id, hc1, hd1, hskew c.2 d.2]
    ring
  have b1 := abs_prod_core_le_one hA hC Rf (i, a.2)
  have b2 := abs_prod_core_le_one hA hC Rf (i, b.2)
  have b3 := abs_prod_core_le_one hA hC Rf (j, c.2)
  have b4 := abs_prod_core_le_one hA hC Rf (j, d.2)
  unfold Scor
  rw [hUe, hWe, Finset.sum_pair hij, hW4, hW4]
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

theorem case4a (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) (hcard : Rf.card = 4)
    (hU : (Rf.image Prod.fst).card = 2) (hW : (Rf.image Prod.snd).card = 4)
    (hO : oddSet Rf Prod.fst = ∅) :
    |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
  have hA := hp.factor_A
  have hC := hp.factor_C
  obtain ⟨hq, hr⟩ := card_cast_pair hp
  have hs' : (14 : ℤ) ≤ s := by exact_mod_cast hs
  have hinj : Set.InjOn Prod.snd (Rf : Set (I × X)) :=
    Finset.card_image_iff.mp (by rw [hW, hcard])
  have h2U : ((Rf.image Prod.fst).card : ℤ) = 2 := by exact_mod_cast hU
  have h4W : ((Rf.image Prod.snd).card : ℤ) = 4 := by exact_mod_cast hW
  have hSF : ∀ k ∈ Rf.image Prod.fst, |SF C Rf k| ≤ 3 := by
    intro k hk
    have hc2 := filter_ne_card_two hcard hU hO hk
    have hinj2 : Set.InjOn Prod.snd ((Rf.filter (fun a => ¬ a.1 = k) : Finset (I × X)) :
        Set (I × X)) := hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have h4 := oddSet_card_two_of_injOn hinj2 hc2
    have hsub : (Rf.filter (fun a => ¬ a.1 = k)).image Prod.snd ⊆ Rf.image Prod.snd :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have h5 := strip_bound_two hC _ Prod.snd _ hsub h4
    unfold SF
    linarith
  have hSS : ∀ z ∈ Rf.image Prod.snd, |SS A Rf z| ≤ 1 := by
    intro z hz
    have h1 := card_filter_ne_of_injOn hinj hz
    have h3 : (Rf.filter (fun a => ¬ a.2 = z)).card % 2 = 1 := by omega
    have hsub : (Rf.filter (fun a => ¬ a.2 = z)).image Prod.fst ⊆ Rf.image Prod.fst :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have h2 : ((Rf.filter (fun a => ¬ a.2 = z)).image Prod.fst).card ≤ 2 := by
      have := Finset.card_le_card hsub
      omega
    have h4 := oddSet_card_one h3 h2
    have h5 := strip_bound_one hA _ Prod.fst _ hsub h4
    unfold SS
    linarith
  have hsumF : ∑ k ∈ Rf.image Prod.fst, |SF C Rf k| ≤ 6 := by
    have h1 := sum_le_card_mul (Rf.image Prod.fst) (fun k => |SF C Rf k|) 3 hSF
    linarith
  have hsumS : ∑ z ∈ Rf.image Prod.snd, |SS A Rf z| ≤ 4 := by
    have h1 := sum_le_card_mul (Rf.image Prod.snd) (fun z => |SS A Rf z|) 1 hSS
    linarith
  have hFA := abs_FA_le hA Rf
  have hFC := abs_FC_le hC Rf
  rw [h2U, hq] at hFA
  rw [h4W, hr] at hFC
  have hP : |FA A Rf| * |FC C Rf| ≤ ((s : ℤ) - 1 - 2) * ((s : ℤ) + 1 - 4) :=
    mul_le_mul hFA hFC (abs_nonneg _) (by linarith)
  by_cases hs14 : s = 14
  · have hs14' : (s : ℤ) = 14 := by exact_mod_cast hs14
    have hs2 : (s : ℤ) ^ 2 = 196 := by rw [hs14']; norm_num
    have hskew : ∀ x y, C y x = -C x y := by
      intro x y
      exact hC.skew (by have := hp.card_X; omega) x y
    obtain ⟨a, b, c, d, i, j, hij, ha1, hb1, hc1, hd1, hab, hac, had, hbc, hbd, hcd, hRfe, hUe⟩ :=
      explicit_pairs hcard hU hW hO
    have hcor := corner4a hA hC hskew hij ha1 hb1 hc1 hd1 hab hac had hbc hbd hcd Rf hRfe hUe
    have hdec := decomp_bound0 hA hC R Rf hRf
    nlinarith [hdec, hP, hsumF, hsumS, hcor, hs14', hs2]
  · have hs16 : 16 ≤ s := by
      obtain ⟨m, hm⟩ := hp.even
      omega
    have hs16' : (16 : ℤ) ≤ s := by exact_mod_cast hs16
    have hdec := decomp_bound hA hC R Rf hRf
    rw [h2U, h4W] at hdec
    nlinarith [hdec, hP, hsumF, hsumS]

theorem case4b (hs : 14 ≤ s) (hp : IsTwinPair s A C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) (hcard : Rf.card = 4)
    (hU : (Rf.image Prod.fst).card = 4) (hW : (Rf.image Prod.snd).card = 2)
    (hO : oddSet Rf Prod.snd = ∅) :
    |rowProdSum (twinH A C) R| < (s : ℤ) ^ 2 - 4 * s := by
  have hA := hp.factor_A
  have hC := hp.factor_C
  obtain ⟨hq, hr⟩ := card_cast_pair hp
  have hs' : (14 : ℤ) ≤ s := by exact_mod_cast hs
  have hinjF : Set.InjOn Prod.fst (Rf : Set (I × X)) :=
    Finset.card_image_iff.mp (by rw [hU, hcard])
  have h4U : ((Rf.image Prod.fst).card : ℤ) = 4 := by exact_mod_cast hU
  have h2W : ((Rf.image Prod.snd).card : ℤ) = 2 := by exact_mod_cast hW
  have hSF : ∀ k ∈ Rf.image Prod.fst, |SF C Rf k| ≤ 1 := by
    intro k hk
    have h1 := card_filter_ne_of_injOn hinjF hk
    have h3 : (Rf.filter (fun a => ¬ a.1 = k)).card % 2 = 1 := by omega
    have hsub : (Rf.filter (fun a => ¬ a.1 = k)).image Prod.snd ⊆ Rf.image Prod.snd :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have h2 : ((Rf.filter (fun a => ¬ a.1 = k)).image Prod.snd).card ≤ 2 := by
      have := Finset.card_le_card hsub
      omega
    have h4 := oddSet_card_one h3 h2
    have h5 := strip_bound_one hC _ Prod.snd _ hsub h4
    unfold SF
    linarith
  have hSS : ∀ z ∈ Rf.image Prod.snd, |SS A Rf z| ≤ 3 := by
    intro z hz
    have hc2 := filter_ne_card_two hcard hW hO hz
    have hinj2 : Set.InjOn Prod.fst ((Rf.filter (fun a => ¬ a.2 = z) : Finset (I × X)) :
        Set (I × X)) := hinjF.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have h4 := oddSet_card_two_of_injOn hinj2 hc2
    have hsub : (Rf.filter (fun a => ¬ a.2 = z)).image Prod.fst ⊆ Rf.image Prod.fst :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have h5 := strip_bound_two hA _ Prod.fst _ hsub h4
    unfold SS
    linarith
  have hsumF : ∑ k ∈ Rf.image Prod.fst, |SF C Rf k| ≤ 4 := by
    have h1 := sum_le_card_mul (Rf.image Prod.fst) (fun k => |SF C Rf k|) 1 hSF
    linarith
  have hsumS : ∑ z ∈ Rf.image Prod.snd, |SS A Rf z| ≤ 6 := by
    have h1 := sum_le_card_mul (Rf.image Prod.snd) (fun z => |SS A Rf z|) 3 hSS
    linarith
  have hFA := abs_FA_le hA Rf
  have hFC := abs_FC_le hC Rf
  rw [h4U, hq] at hFA
  rw [h2W, hr] at hFC
  have hP : |FA A Rf| * |FC C Rf| ≤ ((s : ℤ) - 1 - 4) * ((s : ℤ) + 1 - 2) :=
    mul_le_mul hFA hFC (abs_nonneg _) (by linarith)
  have hdec := decomp_bound hA hC R Rf hRf
  rw [h4U, h2W] at hdec
  nlinarith [hdec, hP, hsumF, hsumS]

end Cases

end TwinHad
