import ProjectionGraphLocalizedEquation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryGeometry

/-- The literal localized variational equation only sees the source on
the actual cutoff support. Both integrability and all-H01 identities are
preserved, so a compact W22 extension may replace the local source. -/
theorem LocalizedGraphPoisson.replace_source
    {Ω T : Set EuclideanPlane} {χ : ℝ → ℝ}
    {η f g P : EuclideanPlane → ℝ}
    (h : LocalizedGraphPoisson Ω T χ η f P)
    (he : EqOn f g (euclideanGraphLift χ '' tsupport η)) :
    LocalizedGraphPoisson Ω T χ η g P := by
  obtain ⟨hu,hv,wu,wv,hgrad,hF,hf,hweak⟩ := h
  have hforce : cutoffForcing (euclideanGraphLift χ ⁻¹' Ω)
      (graphCoefficientField χ) wu.weakGrad (f ∘ euclideanGraphLift χ) η =
      cutoffForcing (euclideanGraphLift χ ⁻¹' Ω)
      (graphCoefficientField χ) wu.weakGrad (g ∘ euclideanGraphLift χ) η := by
    funext x
    unfold cutoffForcing
    by_cases hx : x ∈ tsupport η
    · by_cases hΩx : x ∈ euclideanGraphLift χ ⁻¹' Ω
      · simp only [indicator_of_mem hΩx,Function.comp_apply]
        rw [he ⟨x,hx,rfl⟩]
      · simp only [indicator_of_notMem hΩx]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_mul]
  refine ⟨hu,hv,wu,wv,hgrad,hF,?_,?_⟩
  · rwa [← hforce]
  · intro φ hφ wφ
    simpa only [← hforce] using hweak φ hφ wφ

end RadialPower.ProjectionBoundaryGeometry
