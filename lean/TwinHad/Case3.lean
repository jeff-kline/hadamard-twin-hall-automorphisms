import TwinHad.CasePairs

/-! Border row plus three finite rows with distinct indices on both coordinates (R-03). -/

namespace TwinHad

open Finset

section Case3

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}

/-- One pair of strips: the strip at `i1` plus the strip at `x1` has absolute value at most `2`. -/
theorem pair_strip (hA : IsTwinFactor A) (hC : IsTwinFactor C) {i1 i2 i3 : I} {x1 x2 x3 : X}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (y12 : x1 ≠ x2) (y13 : x1 ≠ x3)
    (y23 : x2 ≠ x3) (U0 : Finset I) (W0 : Finset X)
    (hU0 : ∀ k, k ∈ U0 ↔ (k = i1 ∨ k = i2 ∨ k = i3))
    (hW0 : ∀ z, z ∈ W0 ↔ (z = x1 ∨ z = x2 ∨ z = x3)) (G : I → X → ℤ)
    (hG : ∀ k z, G k z = core A C (i1, x1) (k, z) *
      (core A C (i2, x2) (k, z) * core A C (i3, x3) (k, z))) :
    |∑ z ∈ W0ᶜ, G i1 z + ∑ k ∈ U0ᶜ, G k x1| ≤ 2 := by
  have e1 : ∀ z ∈ W0ᶜ, G i1 z = -(A i2 i1 * A i3 i1) * (C x2 z * C x3 z) := by
    intro z hz
    have hz' : ¬ (z = x1 ∨ z = x2 ∨ z = x3) := mt (hW0 z).mpr (Finset.mem_compl.mp hz)
    have hz1 : z ≠ x1 := fun h => hz' (Or.inl h)
    have hz2 : z ≠ x2 := fun h => hz' (Or.inr (Or.inl h))
    have hz3 : z ≠ x3 := fun h => hz' (Or.inr (Or.inr h))
    have c1 : core A C (i1, x1) (i1, z) = -1 := core_sameI' (Ne.symm hz1) rfl
    have c2 : core A C (i2, x2) (i1, z) = A i2 i1 * C x2 z :=
      core_off' (Ne.symm hz2) (Ne.symm h12)
    have c3 : core A C (i3, x3) (i1, z) = A i3 i1 * C x3 z :=
      core_off' (Ne.symm hz3) (Ne.symm h13)
    rw [hG, c1, c2, c3]
    ring
  have e2 : ∀ k ∈ U0ᶜ, G k x1 = (C x2 x1 * C x3 x1) * (A i2 k * A i3 k) := by
    intro k hk
    have hk' : ¬ (k = i1 ∨ k = i2 ∨ k = i3) := mt (hU0 k).mpr (Finset.mem_compl.mp hk)
    have hk2 : k ≠ i2 := fun h => hk' (Or.inr (Or.inl h))
    have hk3 : k ≠ i3 := fun h => hk' (Or.inr (Or.inr h))
    have c1 : core A C (i1, x1) (k, x1) = 1 := core_sameX' rfl
    have c2 : core A C (i2, x2) (k, x1) = A i2 k * C x2 x1 :=
      core_off' (Ne.symm y12) (Ne.symm hk2)
    have c3 : core A C (i3, x3) (k, x1) = A i3 k * C x3 x1 :=
      core_off' (Ne.symm y13) (Ne.symm hk3)
    rw [hG, c1, c2, c3]
    ring
  have hu : |A i2 i1 * A i3 i1| ≤ 1 := abs_mul_le_one_of (hA.abs_le_one _ _) (hA.abs_le_one _ _)
  have hv : |C x2 x1 * C x3 x1| ≤ 1 := abs_mul_le_one_of (hC.abs_le_one _ _) (hC.abs_le_one _ _)
  have hs1 : ∑ z ∈ W0ᶜ, G i1 z = -(A i2 i1 * A i3 i1) * (-1 - C x2 x1 * C x3 x1) := by
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, gram_compl3 hC y12 y13 y23 W0 hW0]
  have hs2 : ∑ k ∈ U0ᶜ, G k x1 = (C x2 x1 * C x3 x1) * (-1 - A i2 i1 * A i3 i1) := by
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, gram_compl3 hA h12 h13 h23 U0 hU0]
  rw [hs1, hs2]
  rw [abs_le] at hu hv ⊢
  constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]

theorem three_core (hA : IsTwinFactor A) (hC : IsTwinFactor C) {i1 i2 i3 : I} {x1 x2 x3 : X}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (y12 : x1 ≠ x2) (y13 : x1 ≠ x3)
    (y23 : x2 ≠ x3) (G : I → X → ℤ)
    (hG : ∀ k z, G k z = core A C (i1, x1) (k, z) *
      (core A C (i2, x2) (k, z) * core A C (i3, x3) (k, z))) :
    |∑ k ∈ ({i1, i2, i3} : Finset I), ∑ z ∈ ({x1, x2, x3} : Finset X)ᶜ, G k z +
      ∑ k ∈ ({i1, i2, i3} : Finset I)ᶜ, ∑ z ∈ ({x1, x2, x3} : Finset X), G k z| ≤ 6 := by
  have hU0 : ∀ k, k ∈ ({i1, i2, i3} : Finset I) ↔ (k = i1 ∨ k = i2 ∨ k = i3) := by
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hW0 : ∀ z, z ∈ ({x1, x2, x3} : Finset X) ↔ (z = x1 ∨ z = x2 ∨ z = x3) := by
    intro z
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hG2 : ∀ k z, G k z = core A C (i2, x2) (k, z) *
      (core A C (i1, x1) (k, z) * core A C (i3, x3) (k, z)) := by
    intro k z
    rw [hG]
    ring
  have hG3 : ∀ k z, G k z = core A C (i3, x3) (k, z) *
      (core A C (i1, x1) (k, z) * core A C (i2, x2) (k, z)) := by
    intro k z
    rw [hG]
    ring
  have P1 := pair_strip hA hC h12 h13 h23 y12 y13 y23 {i1, i2, i3} {x1, x2, x3} hU0 hW0 G hG
  have P2 := pair_strip hA hC (Ne.symm h12) h23 h13 (Ne.symm y12) y23 y13 {i1, i2, i3}
    {x1, x2, x3} (fun k => by rw [hU0 k]; tauto) (fun z => by rw [hW0 z]; tauto) G hG2
  have P3 := pair_strip hA hC (Ne.symm h13) (Ne.symm h23) h12 (Ne.symm y13) (Ne.symm y23) y12
    {i1, i2, i3} {x1, x2, x3} (fun k => by rw [hU0 k]; tauto) (fun z => by rw [hW0 z]; tauto)
    G hG3
  have n1 : i1 ∉ ({i2, i3} : Finset I) := by simp [h12, h13]
  have n2 : x1 ∉ ({x2, x3} : Finset X) := by simp [y12, y13]
  have e1 : ∑ k ∈ ({i1, i2, i3} : Finset I), ∑ z ∈ ({x1, x2, x3} : Finset X)ᶜ, G k z =
      ∑ z ∈ ({x1, x2, x3} : Finset X)ᶜ, G i1 z + ∑ z ∈ ({x1, x2, x3} : Finset X)ᶜ, G i2 z +
        ∑ z ∈ ({x1, x2, x3} : Finset X)ᶜ, G i3 z := by
    rw [Finset.sum_insert n1, Finset.sum_pair h23]
    ring
  have e2 : ∑ k ∈ ({i1, i2, i3} : Finset I)ᶜ, ∑ z ∈ ({x1, x2, x3} : Finset X), G k z =
      ∑ k ∈ ({i1, i2, i3} : Finset I)ᶜ, G k x1 + ∑ k ∈ ({i1, i2, i3} : Finset I)ᶜ, G k x2 +
        ∑ k ∈ ({i1, i2, i3} : Finset I)ᶜ, G k x3 := by
    rw [Finset.sum_comm, Finset.sum_insert n2, Finset.sum_pair y23]
    ring
  rw [e1, e2]
  rw [abs_le] at P1 P2 P3 ⊢
  constructor <;> linarith [P1.1, P1.2, P2.1, P2.2, P3.1, P3.2]

theorem strips_three (hA : IsTwinFactor A) (hC : IsTwinFactor C) (Rf : Finset (I × X))
    (p1 p2 p3 : I × X) (hRf : Rf = {p1, p2, p3}) (hi12 : p1.1 ≠ p2.1) (hi13 : p1.1 ≠ p3.1)
    (hi23 : p2.1 ≠ p3.1) (hx12 : p1.2 ≠ p2.2) (hx13 : p1.2 ≠ p3.2) (hx23 : p2.2 ≠ p3.2) :
    |Sfst A C Rf + Ssnd A C Rf| ≤ 6 := by
  obtain ⟨i1, x1⟩ := p1
  obtain ⟨i2, x2⟩ := p2
  obtain ⟨i3, x3⟩ := p3
  change i1 ≠ i2 at hi12
  change i1 ≠ i3 at hi13
  change i2 ≠ i3 at hi23
  change x1 ≠ x2 at hx12
  change x1 ≠ x3 at hx13
  change x2 ≠ x3 at hx23
  have hne1 : ((i1, x1) : I × X) ∉ ({(i2, x2), (i3, x3)} : Finset (I × X)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.mk.injEq]
    exact ⟨fun h => hi12 h.1, fun h => hi13 h.1⟩
  have hne2 : ((i2, x2) : I × X) ≠ (i3, x3) := fun h => hi23 (congrArg Prod.fst h)
  have hUe : Rf.image Prod.fst = {i1, i2, i3} := by
    rw [hRf]
    simp only [Finset.image_insert, Finset.image_singleton]
  have hWe : Rf.image Prod.snd = {x1, x2, x3} := by
    rw [hRf]
    simp only [Finset.image_insert, Finset.image_singleton]
  have hG : ∀ k z, ∏ a ∈ Rf, core A C a (k, z) = core A C (i1, x1) (k, z) *
      (core A C (i2, x2) (k, z) * core A C (i3, x3) (k, z)) := by
    intro k z
    rw [hRf, Finset.prod_insert hne1, Finset.prod_pair hne2]
  unfold Sfst Ssnd
  rw [hUe, hWe]
  exact three_core hA hC hi12 hi13 hi23 hx12 hx13 hx23 (fun k z => ∏ a ∈ Rf, core A C a (k, z)) hG

end Case3

end TwinHad
