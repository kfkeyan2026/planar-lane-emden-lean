import ProjectionGraphNormalHigher
import ProjectionNormalL2Bound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine graph equation identifies both actual weak derivatives of
the normal gradient. This is an a.e. identity of real weak derivatives. -/
theorem graph_normal_derivatives_ae {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wt : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x 0) Ω)
    (wn : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x 1) Ω)
    {g : E → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (heq : ∀ φ, DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in Ω, g x*φ x) :
    ((fun x => wn.weakGrad x 0) =ᵐ[volume.restrict Ω] (fun x => wt.weakGrad x 1)) ∧
    ((fun x => wn.weakGrad x 1) =ᵐ[volume.restrict Ω]
      normalSecondFormula (fun x => deriv χ (x 0)) (fun x => deriv (deriv χ) (x 0))
        g (fun x => wt.weakGrad x 0) (fun x => w.weakGrad x 1) (fun x => wt.weakGrad x 1)) := by
  have hVx := weak_mixed_partial_commute (w.isWeakGrad 1) (w.isWeakGrad 0) (wt.isWeakGrad 1)
  have hscalar : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω,
        (w.weakGrad x 0-deriv χ (x 0)*w.weakGrad x 1)*
          (fderiv ℝ φ x) (EuclideanSpace.single 0 1) +
        (-deriv χ (x 0)*w.weakGrad x 0+(1+deriv χ (x 0)^2)*w.weakGrad x 1)*
          (fderiv ℝ φ x) (EuclideanSpace.single 1 1)) = ∫ x in Ω, g x*φ x := by
    intro φ hφ hφc hφs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have h := heq φ (compactC1_memH01_generic hΩ hφ1 hφc hφs)
      (compactC1SobolevWitness hΩ hφ1 hφc)
    refine (integral_congr_ae ?_).trans h
    filter_upwards [] with x
    rw [coefficientPlane_inner]
    obtain ⟨h₀,h₁⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) (w.weakGrad x)
    simp only [graphCoefficientField,compactC1SobolevWitness,WithLp.ofLp_toLp,h₀,h₁]
  have ha1 : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  obtain ⟨hYY,hVy⟩ := graph_normal_weak_derivative hΩ ha1 hc.deriv
    (w.weakGrad_component_memLp 0) (w.weakGrad_component_memLp 1)
    (wt.weakGrad_component_memLp 0) (wt.weakGrad_component_memLp 1) hg
    (wt.isWeakGrad 0) hVx (wt.isWeakGrad 1) hscalar
  refine ⟨?_,?_⟩
  · exact (hVx.ae_eq hΩ (wn.isWeakGrad 0)
      ((wt.weakGrad_component_memLp 1).locallyIntegrable (by norm_num))
      ((wn.weakGrad_component_memLp 0).locallyIntegrable (by norm_num))).symm
  · exact (hVy.ae_eq hΩ (wn.isWeakGrad 1)
      (hYY.locallyIntegrable (by norm_num))
      ((wn.weakGrad_component_memLp 1).locallyIntegrable (by norm_num))).symm

end RadialPower.ProjectionBoundaryRegularity
