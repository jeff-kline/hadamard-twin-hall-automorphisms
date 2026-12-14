import TwinHad.Columns
import TwinHad.OddSet

/-! Decomposition bound and crude bounds for `rowProdSum (twinH A C) R` (R-03). -/

namespace TwinHad

open Finset

theorem abs_prod_le_one' {α : Type*} (T : Finset α) (f : α → ℤ) (hf : ∀ a, |f a| ≤ 1) :
    |∏ a ∈ T, f a| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun a _ => abs_nonneg _) (fun a _ => hf a)

theorem abs_five_le (a b c d e : ℤ) : |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  have h3 := le_abs_self b
  have h4 := neg_abs_le b
  have h5 := le_abs_self c
  have h6 := neg_abs_le c
  have h7 := le_abs_self d
  have h8 := neg_abs_le d
  have h9 := le_abs_self e
  have h10 := neg_abs_le e
  rw [abs_le]
  constructor <;> linarith

theorem abs_four_le (a b c d : ℤ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  have h3 := le_abs_self b
  have h4 := neg_abs_le b
  have h5 := le_abs_self c
  have h6 := neg_abs_le c
  have h7 := le_abs_self d
  have h8 := neg_abs_le d
  rw [abs_le]
  constructor <;> linarith

theorem abs_decomp3 (a r s1 s2 c : ℤ) : |a + r + s1 + s2 + c| ≤ |a| + |r| + |s1 + s2| + |c| := by
  have e : a + r + s1 + s2 + c = a + r + (s1 + s2) + c := by ring
  rw [e]
  exact abs_four_le _ _ _ _

theorem sum_le_card_mul {α : Type*} (T : Finset α) (f : α → ℤ) (c : ℤ) (h : ∀ a ∈ T, f a ≤ c) :
    ∑ a ∈ T, f a ≤ (T.card : ℤ) * c := by
  calc ∑ a ∈ T, f a ≤ ∑ a ∈ T, c := Finset.sum_le_sum h
    _ = (T.card : ℤ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

section Defs

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- Region factor on the first coordinate. -/
def FA (A : Matrix I I ℤ) (Rf : Finset (I × X)) : ℤ :=
  ∑ k ∈ (Rf.image Prod.fst)ᶜ, ∏ a ∈ Rf, A a.1 k

/-- Region factor on the second coordinate. -/
def FC (C : Matrix X X ℤ) (Rf : Finset (I × X)) : ℤ :=
  ∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf, C a.2 z

/-- Strip at a used first index `k` (as an `X`-sum over the rows with other first index). -/
def SF (C : Matrix X X ℤ) (Rf : Finset (I × X)) (k : I) : ℤ :=
  ∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf.filter (fun a => ¬ a.1 = k), C a.2 z

/-- Strip at a used second index `z`. -/
def SS (A : Matrix I I ℤ) (Rf : Finset (I × X)) (z : X) : ℤ :=
  ∑ k ∈ (Rf.image Prod.fst)ᶜ, ∏ a ∈ Rf.filter (fun a => ¬ a.2 = z), A a.1 k

def Sfst (A : Matrix I I ℤ) (C : Matrix X X ℤ) (Rf : Finset (I × X)) : ℤ :=
  ∑ k ∈ Rf.image Prod.fst, ∑ z ∈ (Rf.image Prod.snd)ᶜ, ∏ a ∈ Rf, core A C a (k, z)

def Ssnd (A : Matrix I I ℤ) (C : Matrix X X ℤ) (Rf : Finset (I × X)) : ℤ :=
  ∑ k ∈ (Rf.image Prod.fst)ᶜ, ∑ z ∈ Rf.image Prod.snd, ∏ a ∈ Rf, core A C a (k, z)

def Scor (A : Matrix I I ℤ) (C : Matrix X X ℤ) (Rf : Finset (I × X)) : ℤ :=
  ∑ k ∈ Rf.image Prod.fst, ∑ z ∈ Rf.image Prod.snd, ∏ a ∈ Rf, core A C a (k, z)

variable {A : Matrix I I ℤ} {C : Matrix X X ℤ}

theorem decomp_eq (R : Finset (Option (I × X))) (Rf : Finset (I × X))
    (hRf : Rf = Finset.eraseNone R) :
    rowProdSum (twinH A C) R =
      1 + FA A Rf * FC C Rf + Sfst A C Rf + Ssnd A C Rf + Scor A C Rf := by
  rw [rowProdSum_decomp A C R Rf hRf, region_sum]
  rfl

theorem abs_FA_le (hA : IsTwinFactor A) (Rf : Finset (I × X)) :
    |FA A Rf| ≤ (Fintype.card I : ℤ) - (Rf.image Prod.fst).card := by
  unfold FA
  exact abs_sum_compl_le_card (fun k => ∏ a ∈ Rf, A a.1 k)
    (fun k => abs_prod_le_one' Rf (fun a => A a.1 k) (fun a => hA.abs_le_one _ _)) _

theorem abs_FC_le (hC : IsTwinFactor C) (Rf : Finset (I × X)) :
    |FC C Rf| ≤ (Fintype.card X : ℤ) - (Rf.image Prod.snd).card := by
  unfold FC
  exact abs_sum_compl_le_card (fun z => ∏ a ∈ Rf, C a.2 z)
    (fun z => abs_prod_le_one' Rf (fun a => C a.2 z) (fun a => hC.abs_le_one _ _)) _

theorem abs_sumprod_snd (hC : IsTwinFactor C) (T : Finset (I × X)) (W : Finset X) :
    |∑ z ∈ Wᶜ, ∏ a ∈ T, C a.2 z| ≤ (Fintype.card X : ℤ) - W.card :=
  abs_sum_compl_le_card (fun z => ∏ a ∈ T, C a.2 z)
    (fun z => abs_prod_le_one' T (fun a => C a.2 z) (fun a => hC.abs_le_one _ _)) W

theorem abs_sumprod_fst (hA : IsTwinFactor A) (T : Finset (I × X)) (W : Finset I) :
    |∑ k ∈ Wᶜ, ∏ a ∈ T, A a.1 k| ≤ (Fintype.card I : ℤ) - W.card :=
  abs_sum_compl_le_card (fun k => ∏ a ∈ T, A a.1 k)
    (fun k => abs_prod_le_one' T (fun a => A a.1 k) (fun a => hA.abs_le_one _ _)) W

theorem abs_SF_le (hC : IsTwinFactor C) (Rf : Finset (I × X)) (k : I) :
    |SF C Rf k| ≤ (Fintype.card X : ℤ) - (Rf.image Prod.snd).card :=
  abs_sumprod_snd hC _ _

theorem abs_SS_le (hA : IsTwinFactor A) (Rf : Finset (I × X)) (z : X) :
    |SS A Rf z| ≤ (Fintype.card I : ℤ) - (Rf.image Prod.fst).card :=
  abs_sumprod_fst hA _ _

theorem abs_Sfst_le (hA : IsTwinFactor A) (Rf : Finset (I × X)) :
    |Sfst A C Rf| ≤ ∑ k ∈ Rf.image Prod.fst, |SF C Rf k| := by
  unfold Sfst
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun k _ => abs_strip_fst hA Rf k)

theorem abs_Ssnd_le (hC : IsTwinFactor C) (Rf : Finset (I × X)) :
    |Ssnd A C Rf| ≤ ∑ z ∈ Rf.image Prod.snd, |SS A Rf z| := by
  unfold Ssnd
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun z _ => abs_strip_snd hC Rf z)

theorem decomp_bound0 (hA : IsTwinFactor A) (hC : IsTwinFactor C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) :
    |rowProdSum (twinH A C) R| ≤ 1 + |FA A Rf| * |FC C Rf| +
      ∑ k ∈ Rf.image Prod.fst, |SF C Rf k| + ∑ z ∈ Rf.image Prod.snd, |SS A Rf z| +
      |Scor A C Rf| := by
  rw [decomp_eq R Rf hRf]
  refine (abs_five_le _ _ _ _ _).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add (by simp) (le_of_eq (abs_mul _ _)))
    (abs_Sfst_le hA Rf)) (abs_Ssnd_le hC Rf)) le_rfl

theorem decomp_bound (hA : IsTwinFactor A) (hC : IsTwinFactor C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R) :
    |rowProdSum (twinH A C) R| ≤ 1 + |FA A Rf| * |FC C Rf| +
      ∑ k ∈ Rf.image Prod.fst, |SF C Rf k| + ∑ z ∈ Rf.image Prod.snd, |SS A Rf z| +
      ((Rf.image Prod.fst).card : ℤ) * (Rf.image Prod.snd).card := by
  have h0 := decomp_bound0 hA hC R Rf hRf
  have hc : |Scor A C Rf| ≤ ((Rf.image Prod.fst).card : ℤ) * (Rf.image Prod.snd).card :=
    abs_corner_le hA hC Rf (Rf.image Prod.fst) (Rf.image Prod.snd)
  linarith

theorem crude_total (hA : IsTwinFactor A) (hC : IsTwinFactor C) (R : Finset (Option (I × X)))
    (Rf : Finset (I × X)) (hRf : Rf = Finset.eraseNone R)
    (hqr : (Fintype.card I : ℤ) ≤ Fintype.card X) :
    |rowProdSum (twinH A C) R| ≤ 1 + |FA A Rf| * |FC C Rf| +
      (Fintype.card X : ℤ) * (((Rf.image Prod.fst).card : ℤ) + (Rf.image Prod.snd).card) := by
  have h0 := decomp_bound hA hC R Rf hRf
  have hsf : ∑ k ∈ Rf.image Prod.fst, |SF C Rf k| ≤
      ((Rf.image Prod.fst).card : ℤ) * ((Fintype.card X : ℤ) - (Rf.image Prod.snd).card) :=
    sum_le_card_mul _ _ _ (fun k _ => abs_SF_le hC Rf k)
  have hss : ∑ z ∈ Rf.image Prod.snd, |SS A Rf z| ≤
      ((Rf.image Prod.snd).card : ℤ) * ((Fintype.card I : ℤ) - (Rf.image Prod.fst).card) :=
    sum_le_card_mul _ _ _ (fun z _ => abs_SS_le hA Rf z)
  have hw0 : (0 : ℤ) ≤ (Rf.image Prod.snd).card := Nat.cast_nonneg _
  have hu0 : (0 : ℤ) ≤ (Rf.image Prod.fst).card := Nat.cast_nonneg _
  have hm : 0 ≤ ((Rf.image Prod.snd).card : ℤ) *
      ((Fintype.card X : ℤ) - Fintype.card I + (Rf.image Prod.fst).card) :=
    mul_nonneg hw0 (by linarith)
  nlinarith

theorem crude_arith {s : ℕ} (hs : 14 ≤ s) {S P u w : ℤ}
    (hS : S ≤ 1 + P + ((s : ℤ) + 1) * (u + w)) (hP : P ≤ 2 * ((s : ℤ) + 1))
    (hu : u + w ≤ 7) : S < (s : ℤ) ^ 2 - 4 * s := by
  have hs' : (14 : ℤ) ≤ s := by exact_mod_cast hs
  nlinarith [mul_nonneg (sub_nonneg.2 hs') (by linarith : (0 : ℤ) ≤ (s : ℤ) + 1),
    mul_nonneg (by linarith : (0 : ℤ) ≤ (s : ℤ) + 1) (by linarith : (0 : ℤ) ≤ 7 - (u + w))]

end Defs

end TwinHad
