import TwinHad.Pair
import TwinHad.Columns

/-! Auxiliary proof of `rect_value` (wired into `Statements.lean` once it compiles). -/

namespace TwinHad

open Finset

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem rect_value_aux {s : ℕ} {A : Matrix I I ℤ} {C : Matrix X X ℤ}
    (hs : 4 ≤ s) (hp : IsTwinPair s A C) {i j : I} {x y : X} (hij : i ≠ j) (hxy : x ≠ y) :
    rowProdSum (twinH A C)
        ({some (i, x), some (i, y), some (j, x), some (j, y)} : Finset (Option (I × X))) =
      (s : ℤ) ^ 2 - 4 * s := by
  have hA := hp.factor_A
  have hC := hp.factor_C
  have hcI := hp.card_I
  have hcX := hp.card_X
  have hRf : Finset.eraseNone ({some (i, x), some (i, y), some (j, x), some (j, y)} :
      Finset (Option (I × X))) = {(i, x), (i, y), (j, x), (j, y)} := by
    ext p
    simp [Finset.mem_eraseNone]
  have n1 : (i, x) ∉ ({(i, y), (j, x), (j, y)} : Finset (I × X)) := by simp [hxy, hij]
  have n2 : (i, y) ∉ ({(j, x), (j, y)} : Finset (I × X)) := by simp [hij]
  have n3 : (j, x) ≠ (j, y) := by simp [hxy]
  have hprod : ∀ p : I × X,
      ∏ a ∈ ({(i, x), (i, y), (j, x), (j, y)} : Finset (I × X)), core A C a p =
        core A C (i, x) p * core A C (i, y) p * core A C (j, x) p * core A C (j, y) p := by
    intro p
    rw [Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_pair n3]
    ring
  obtain ⟨F, hF⟩ : ∃ F : I → X → ℤ, ∀ k z, F k z = core A C (i, x) (k, z) *
      core A C (i, y) (k, z) * core A C (j, x) (k, z) * core A C (j, y) (k, z) :=
    ⟨_, fun _ _ => rfl⟩
  have hsum : ∑ p : I × X, ∏ a ∈ ({(i, x), (i, y), (j, x), (j, y)} : Finset (I × X)),
      core A C a p = ∑ p : I × X, F p.1 p.2 :=
    Finset.sum_congr rfl (fun p _ => by rw [hprod p, hF])
  rw [rowProdSum_twinH, hRf, hsum, sum_split4 ({i, j} : Finset I) ({x, y} : Finset X) F]
  have hq : (Fintype.card I : ℤ) = (s : ℤ) - 1 := by omega
  have hr : (Fintype.card X : ℤ) = (s : ℤ) + 1 := by omega
  have hcU : ((({i, j} : Finset I)ᶜ).card : ℤ) = (Fintype.card I : ℤ) - 2 := by
    have := Finset.card_add_card_compl ({i, j} : Finset I)
    rw [Finset.card_pair hij] at this
    omega
  have hcW : ((({x, y} : Finset X)ᶜ).card : ℤ) = (Fintype.card X : ℤ) - 2 := by
    have := Finset.card_add_card_compl ({x, y} : Finset X)
    rw [Finset.card_pair hxy] at this
    omega
  -- region
  have hF1 : ∀ k ∈ ({i, j} : Finset I)ᶜ, ∀ z ∈ ({x, y} : Finset X)ᶜ, F k z = 1 := by
    intro k hk z hz
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk hz
    have ki : i ≠ k := fun h => hk.1 h.symm
    have kj : j ≠ k := fun h => hk.2 h.symm
    have xz : x ≠ z := fun h => hz.1 h.symm
    have yz : y ≠ z := fun h => hz.2 h.symm
    rw [hF, core_off' xz ki, core_off' yz ki, core_off' xz kj, core_off' yz kj]
    have e1 := hA.mul_self_offdiag ki
    have e2 := hA.mul_self_offdiag kj
    have e3 := hC.mul_self_offdiag xz
    have e4 := hC.mul_self_offdiag yz
    calc A i k * C x z * (A i k * C y z) * (A j k * C x z) * (A j k * C y z)
        = (A i k * A i k) * (A j k * A j k) * (C x z * C x z) * (C y z * C y z) := by ring
      _ = 1 := by simp [e1, e2, e3, e4]
  have hT1 : ∑ k ∈ ({i, j} : Finset I)ᶜ, ∑ z ∈ ({x, y} : Finset X)ᶜ, F k z =
      ((Fintype.card I : ℤ) - 2) * ((Fintype.card X : ℤ) - 2) := by
    have h1 : ∑ k ∈ ({i, j} : Finset I)ᶜ, ∑ z ∈ ({x, y} : Finset X)ᶜ, F k z =
        ∑ k ∈ ({i, j} : Finset I)ᶜ, ∑ z ∈ ({x, y} : Finset X)ᶜ, (1 : ℤ) :=
      Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun z hz => hF1 k hk z hz))
    rw [h1]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcU, hcW]
  -- strips at i, j
  have hFi : ∀ z ∈ ({x, y} : Finset X)ᶜ, F i z = C x z * C y z := by
    intro z hz
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have xz : x ≠ z := fun h => hz.1 h.symm
    have yz : y ≠ z := fun h => hz.2 h.symm
    have e := hA.mul_self_offdiag hij.symm
    rw [hF, core_sameI' xz rfl, core_sameI' yz rfl, core_off' xz hij.symm, core_off' yz hij.symm]
    linear_combination (C x z * C y z) * e
  have hFj : ∀ z ∈ ({x, y} : Finset X)ᶜ, F j z = C x z * C y z := by
    intro z hz
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have xz : x ≠ z := fun h => hz.1 h.symm
    have yz : y ≠ z := fun h => hz.2 h.symm
    have e := hA.mul_self_offdiag hij
    rw [hF, core_off' xz hij, core_off' yz hij, core_sameI' xz rfl, core_sameI' yz rfl]
    linear_combination (C x z * C y z) * e
  have hT2 : ∑ k ∈ ({i, j} : Finset I), ∑ z ∈ ({x, y} : Finset X)ᶜ, F k z = -2 := by
    rw [Finset.sum_pair hij, Finset.sum_congr rfl hFi, Finset.sum_congr rfl hFj,
      hC.sum_compl_pair_gram hxy]
    norm_num
  -- strips at x, y
  have hFk : ∀ k ∈ ({i, j} : Finset I)ᶜ, F k x + F k y = 2 * (A i k * A j k) := by
    intro k hk
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have ki : i ≠ k := fun h => hk.1 h.symm
    have kj : j ≠ k := fun h => hk.2 h.symm
    have e3 := hC.mul_self_offdiag hxy.symm
    have e4 := hC.mul_self_offdiag hxy
    have hx : F k x = A i k * A j k := by
      rw [hF, core_sameX' (i := i) (j := k) (x := x) (y := x) rfl, core_off' hxy.symm ki,
        core_sameX' (i := j) (j := k) (x := x) (y := x) rfl, core_off' hxy.symm kj]
      linear_combination (A i k * A j k) * e3
    have hy : F k y = A i k * A j k := by
      rw [hF, core_off' hxy ki, core_sameX' (i := i) (j := k) (x := y) (y := y) rfl,
        core_off' hxy kj, core_sameX' (i := j) (j := k) (x := y) (y := y) rfl]
      linear_combination (A i k * A j k) * e4
    rw [hx, hy]
    ring
  have hT3 : ∑ k ∈ ({i, j} : Finset I)ᶜ, ∑ z ∈ ({x, y} : Finset X), F k z = -2 := by
    have h1 : ∀ k ∈ ({i, j} : Finset I)ᶜ, ∑ z ∈ ({x, y} : Finset X), F k z =
        2 * (A i k * A j k) := fun k hk => by rw [Finset.sum_pair hxy]; exact hFk k hk
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hA.sum_compl_pair_gram hij]
    norm_num
  -- corners
  have c1 : F i x = -(A j i * C y x) := by
    rw [hF, core_sameX' (i := i) (j := i) (x := x) (y := x) rfl,
      core_sameI' (i := i) (j := i) hxy.symm rfl,
      core_sameX' (i := j) (j := i) (x := x) (y := x) rfl, core_off' hxy.symm hij.symm]
    ring
  have c2 : F i y = -(A j i * C x y) := by
    rw [hF, core_sameI' (i := i) (j := i) hxy rfl,
      core_sameX' (i := i) (j := i) (x := y) (y := y) rfl, core_off' hxy hij.symm,
      core_sameX' (i := j) (j := i) (x := y) (y := y) rfl]
    ring
  have c3 : F j x = -(A i j * C y x) := by
    rw [hF, core_sameX' (i := i) (j := j) (x := x) (y := x) rfl, core_off' hxy.symm hij,
      core_sameX' (i := j) (j := j) (x := x) (y := x) rfl,
      core_sameI' (i := j) (j := j) hxy.symm rfl]
    ring
  have c4 : F j y = -(A i j * C x y) := by
    rw [hF, core_off' hxy hij, core_sameX' (i := i) (j := j) (x := y) (y := y) rfl,
      core_sameI' (i := j) (j := j) hxy rfl,
      core_sameX' (i := j) (j := j) (x := y) (y := y) rfl]
    ring
  have hT4 : ∑ k ∈ ({i, j} : Finset I), ∑ z ∈ ({x, y} : Finset X), F k z = 0 := by
    rw [Finset.sum_pair hij, Finset.sum_pair hxy, Finset.sum_pair hxy, c1, c2, c3, c4]
    linear_combination (-1 : ℤ) * hp.corner_zero i j x y
  rw [hT1, hT2, hT3, hT4, hq, hr]
  ring

end TwinHad
