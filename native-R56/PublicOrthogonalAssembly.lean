import Mathlib

set_option linter.deprecated false
namespace PublicOrthogonalAssembly

variable {H I : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V : I → Submodule ℝ H)

abbrev J := Σ i : I, Fin (Module.finrank ℝ (V i))

variable [∀ i, FiniteDimensional ℝ (V i)]

noncomputable def v (a : J V) : H :=
  (stdOrthonormalBasis ℝ (V a.1) a.2 : V a.1)

theorem orthonormal_v
    (horth : ∀ i j : I, i ≠ j →
      ∀ x ∈ V i, ∀ y ∈ V j, inner ℝ x y = 0) :
    Orthonormal ℝ (v V) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j
  · subst j
    have hblock :=
      (orthonormal_iff_ite.mp
        (stdOrthonormalBasis ℝ (V i)).orthonormal) k l
    change inner ℝ (stdOrthonormalBasis ℝ (V i) k)
        (stdOrthonormalBasis ℝ (V i) l) =
      (if (⟨i, k⟩ : J V) = ⟨i, l⟩ then 1 else 0)
    by_cases hkl : k = l
    · subst l
      simpa only [if_pos rfl] using hblock
    · have hne : (⟨i, k⟩ : J V) ≠ ⟨i, l⟩ := by
        intro h
        cases h
        exact hkl rfl
      simpa only [if_neg hkl, if_neg hne] using hblock
  · have hne : (⟨i, k⟩ : J V) ≠ ⟨j, l⟩ :=
      fun h => hij (congrArg Sigma.fst h)
    rw [if_neg hne]
    exact horth i j hij
      (v V ⟨i, k⟩) (stdOrthonormalBasis ℝ (V i) k).property
      (v V ⟨j, l⟩) (stdOrthonormalBasis ℝ (V j) l).property

theorem span_range_v :
    Submodule.span ℝ (Set.range (v V)) = iSup V := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, k⟩, rfl⟩
    exact (le_iSup V i) (stdOrthonormalBasis ℝ (V i) k).property
  · apply iSup_le
    intro i
    let b := stdOrthonormalBasis ℝ (V i)
    have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
      simpa using b.toBasis.span_eq
    have hmap :
        (Submodule.span ℝ (Set.range b)).map (V i).subtype ≤
          Submodule.span ℝ (Set.range (v V)) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨⟨i, k⟩, rfl⟩
    intro x hx
    have hx' : (⟨x, hx⟩ : V i) ∈ Submodule.span ℝ (Set.range b) := by
      rw [hspan]
      exact Submodule.mem_top
    exact hmap
      (show x ∈ (Submodule.span ℝ (Set.range b)).map (V i).subtype from
        ⟨⟨x, hx⟩, hx', rfl⟩)

variable [CompleteSpace H]

noncomputable def hilbertBasis
    (horth : ∀ i j : I, i ≠ j →
      ∀ x ∈ V i, ∀ y ∈ V j, inner ℝ x y = 0)
    (hdense : (iSup V).orthogonal = ⊥) :
    HilbertBasis (J V) ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_v V horth) (by
    rw [span_range_v V]
    exact hdense)

@[simp] theorem hilbertBasis_apply
    (horth : ∀ i j : I, i ≠ j →
      ∀ x ∈ V i, ∀ y ∈ V j, inner ℝ x y = 0)
    (hdense : (iSup V).orthogonal = ⊥) (a : J V) :
    hilbertBasis V horth hdense a = v V a := by
  simp [hilbertBasis]

end PublicOrthogonalAssembly
