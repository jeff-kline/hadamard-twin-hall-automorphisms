import TwinHad.Defs

/-! Pure combinatorics for the recovery step: a forward-adjacency-preserving bijection of rook
graphs `I × X → I' × X'` with `2 ≤ |I| < |X|` is a product of bijections (BRIEF Recovery step 3). -/

namespace TwinHad

theorem rookAdj_def {I X : Type*} {p p' : I × X} :
    rookAdj p p' ↔ p ≠ p' ∧ (p.1 = p'.1 ∨ p.2 = p'.2) := Iff.rfl

/-- (a) A family of more than `|I'|` points of `I' × X'`, any two sharing a coordinate, lies on one
`first-coordinate` line. -/
theorem rook_clique_fst {I' X' Y : Type*} [Fintype I'] [Fintype Y] (φ : Y → I' × X')
    (hφ : Function.Injective φ)
    (hpair : ∀ y z, y ≠ z → ((φ y).1 = (φ z).1 ∨ (φ y).2 = (φ z).2))
    (hcard : Fintype.card I' < Fintype.card Y) : ∀ y z, (φ y).1 = (φ z).1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨y, z, hyz⟩ := hcon
  have hne : y ≠ z := fun h => hyz (by rw [h])
  have h2 : (φ y).2 = (φ z).2 := (hpair y z hne).resolve_left hyz
  have key : ∀ w, (φ w).2 = (φ y).2 := by
    intro w
    by_cases hwy : w = y
    · rw [hwy]
    by_cases hwz : w = z
    · rw [hwz, h2]
    rcases hpair w y hwy with h | h
    · rcases hpair w z hwz with h' | h'
      · exact absurd (h.symm.trans h') hyz
      · exact h'.trans h2.symm
    · exact h
  have hinj : Function.Injective (fun w => (φ w).1) := by
    intro w w' hw
    apply hφ
    exact Prod.ext hw ((key w).trans (key w').symm)
  exact absurd (Fintype.card_le_of_injective _ hinj) (not_le.mpr hcard)

theorem rook_product_form_aux {I X I' X' : Type*} [Fintype I] [Fintype X] [Fintype I']
    [Fintype X'] (σ : I × X ≃ I' × X')
    (hI : Fintype.card I = Fintype.card I') (hX : Fintype.card X = Fintype.card X')
    (h2 : 2 ≤ Fintype.card I) (hlt : Fintype.card I < Fintype.card X)
    (hadj : ∀ p p' : I × X, rookAdj p p' → rookAdj (σ p) (σ p')) :
    ∃ (f : I ≃ I') (g : X ≃ X'), ∀ p, σ p = (f p.1, g p.2) := by
  obtain ⟨i0⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  -- (b) the image of each first-line lies on one first-line
  have hrow : ∀ i x, (σ (i, x)).1 = (σ (i, x0)).1 := by
    intro i x
    have hinj : Function.Injective (fun x => σ (i, x)) := by
      intro a b hab
      have := σ.injective hab
      simpa using this
    have hpair : ∀ a b : X, a ≠ b → ((σ (i, a)).1 = (σ (i, b)).1 ∨ (σ (i, a)).2 = (σ (i, b)).2) := by
      intro a b hab
      exact (rookAdj_def.mp (hadj (i, a) (i, b)
        (rookAdj_def.mpr ⟨fun h => hab (congrArg Prod.snd h), Or.inl rfl⟩))).2
    have hcard : Fintype.card I' < Fintype.card X := by omega
    exact rook_clique_fst (fun x => σ (i, x)) hinj hpair hcard x x0
  obtain ⟨f0, hf0⟩ : ∃ f0 : I → I', ∀ i x, (σ (i, x)).1 = f0 i :=
    ⟨fun i => (σ (i, x0)).1, hrow⟩
  -- second coordinates along a first-line are a bijection
  have hφbij : ∀ i, Function.Bijective (fun x => (σ (i, x)).2) := by
    intro i
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hX⟩
    intro a b hab
    have hfirst : (σ (i, a)).1 = (σ (i, b)).1 := by rw [hf0 i a, hf0 i b]
    have := σ.injective (Prod.ext hfirst hab)
    simpa using this
  have hfinj : Function.Injective f0 := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := (hφbij i).2 ((σ (j, x0)).2)
    have heq : σ (i, x) = σ (j, x0) := by
      apply Prod.ext
      · exact (hf0 i x).trans (hij.trans (hf0 j x0).symm)
      · exact hx
    have := σ.injective heq
    exact hne (congrArg Prod.fst this)
  have hfbij : Function.Bijective f0 :=
    (Fintype.bijective_iff_injective_and_card f0).mpr ⟨hfinj, hI⟩
  -- (d) second coordinate does not depend on the first index
  have hd : ∀ i j x, (σ (i, x)).2 = (σ (j, x)).2 := by
    intro i j x
    by_cases hij : i = j
    · rw [hij]
    · rcases (rookAdj_def.mp (hadj (i, x) (j, x)
        (rookAdj_def.mpr ⟨fun h => hij (congrArg Prod.fst h), Or.inr rfl⟩))).2 with h | h
      · exact absurd (hfinj ((hf0 i x).symm.trans (h.trans (hf0 j x)))) hij
      · exact h
  obtain ⟨g0, hg0⟩ : ∃ g0 : X → X', ∀ i x, (σ (i, x)).2 = g0 x :=
    ⟨fun x => (σ (i0, x)).2, fun i x => hd i i0 x⟩
  have hginj : Function.Injective g0 := by
    intro a b hab
    have hfirst : (σ (i0, a)).1 = (σ (i0, b)).1 := by rw [hf0 i0 a, hf0 i0 b]
    have hsecond : (σ (i0, a)).2 = (σ (i0, b)).2 := by rw [hg0 i0 a, hg0 i0 b, hab]
    have := σ.injective (Prod.ext hfirst hsecond)
    simpa using this
  have hgbij : Function.Bijective g0 :=
    (Fintype.bijective_iff_injective_and_card g0).mpr ⟨hginj, hX⟩
  refine ⟨Equiv.ofBijective f0 hfbij, Equiv.ofBijective g0 hgbij, ?_⟩
  intro p
  exact Prod.ext (hf0 p.1 p.2) (hg0 p.1 p.2)

end TwinHad
