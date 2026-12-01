import PaperProjectedSchur

set_option linter.deprecated false
set_option autoImplicit false
noncomputable section
open Set ContinuousLinearMap
namespace PlanarArxiv.ProjectedSchur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A compact Schur perturbation has an attained finite negative index,
including when its kernel is nontrivial. -/
theorem schur_finite_negative_index (C D : H →L[ℝ] H)
    (hc : IsCompactOperator C) (hd : IsCompactOperator D) :
    (∀ V : Submodule ℝ H,
      Galerkin.StrictlyNegativeOn (fun x => inner ℝ (schur C D x) x) V →
      FiniteDimensional ℝ V) ∧
    ∃ d : ℕ, IsGreatest (PaperRelativeIndex.negativeDimensions
      (fun x => inner ℝ (schur C D x) x)) d := by
  obtain ⟨N,hN⟩ := ReverseSchur.uniform_finrank_nonpositive_schur C D
    (Ring.inverse (1+C)) hc hd
  have hV (V : Submodule ℝ H)
      (hv : Galerkin.StrictlyNegativeOn (fun x => inner ℝ (schur C D x) x) V) :
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ N := by
    apply hN V
    intro x hx
    by_cases hz : x=0
    · subst x
      simp
    · exact (hv x hx hz).le
  refine ⟨fun V hv => (hV V hv).1,?_⟩
  let S := PaperRelativeIndex.negativeDimensions (fun x => inner ℝ (schur C D x) x)
  have hne : S.Nonempty := by
    refine ⟨0,⊥,?_,by simp⟩
    intro x hx hn
    exact (hn (by simpa using hx)).elim
  have hb : BddAbove S := by
    refine ⟨N,?_⟩
    rintro d ⟨V,hv,rfl⟩
    exact (hV V hv).2
  exact ⟨sSup S,Nat.sSup_mem hne hb,fun _ hm => le_csSup hb hm⟩

end PlanarArxiv.ProjectedSchur
