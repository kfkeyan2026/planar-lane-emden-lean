import ProjectionGraphNormalDerivative
import ProjectionGraphTangentialSecond
import ProjectionWeakMixedDerivative
import ProjectionWeakForcingReduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators

namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine finite-C2 compact graph and the actual weak Poisson equation
give every second weak derivative in L2 on the half-plane. Neither second
derivatives nor their difference-quotient estimates are assumptions. -/
theorem compact_graph_poisson_H2 {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane) {g : E → ℝ}
    (hg : MemLp g 2 (volume.restrict UpperHalfPlane))
    (heq : ∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
      (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in UpperHalfPlane, g x*φ x) :
    ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x j) UpperHalfPlane := by
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨C,_,hC⟩ := compact_graph_poisson_tangential_second hχ hc
  obtain ⟨XX,hXX,hUx,_⟩ := hC hu w hg heq 0
  obtain ⟨XY,hXY,hVx,_⟩ := hC hu w hg heq 1
  have hUy := weak_mixed_partial_commute (w.isWeakGrad 0) (w.isWeakGrad 1) hVx
  have hscalar : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ UpperHalfPlane →
      (∫ x in UpperHalfPlane,
        (w.weakGrad x 0-deriv χ (x 0)*w.weakGrad x 1)*
          (fderiv ℝ φ x) (EuclideanSpace.single 0 1) +
        (-deriv χ (x 0)*w.weakGrad x 0+(1+deriv χ (x 0)^2)*w.weakGrad x 1)*
          (fderiv ℝ φ x) (EuclideanSpace.single 1 1)) =
        ∫ x in UpperHalfPlane, g x*φ x := by
    intro φ hφ hφc hφs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have h := heq φ (compactC1_memH01_generic hΩ hφ1 hφc hφs)
      (compactC1SobolevWitness hΩ hφ1 hφc)
    refine (integral_congr_ae ?_).trans h
    filter_upwards [] with x
    rw [coefficientPlane_inner]
    obtain ⟨h₀,h₁⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) (w.weakGrad x)
    simp only [graphCoefficientField,compactC1SobolevWitness,WithLp.ofLp_toLp,h₀,h₁]
  obtain ⟨hYY,hVy⟩ := graph_normal_weak_derivative hΩ hχ.deriv' hc.deriv
    (w.weakGrad_component_memLp 0) (w.weakGrad_component_memLp 1) hXX hXY hg hUx hVx hUy hscalar
  intro j
  refine ⟨w.weakGrad_component_memLp j,?_⟩
  intro i
  fin_cases j <;> fin_cases i
  · exact ⟨XX,hXX,hUx⟩
  · exact ⟨XY,hXY,hUy⟩
  · exact ⟨XY,hXY,hVx⟩
  · exact ⟨_,hYY,hVy⟩

/-- A vector Sobolev forcing is reduced by actual H01 integration by parts.
Thus the graph H2 theorem applies to the localization equation with source
`g - div(F)`; no zero trace or compact support of F is needed here. -/
theorem compact_graph_forcing_H2 {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane) {F : E → E} {g : E → ℝ}
    (wF : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => F x j) UpperHalfPlane)
    (hg : MemLp g 2 (volume.restrict UpperHalfPlane))
    (heq : ∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
      (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in UpperHalfPlane, ⟪F x,wφ.weakGrad x⟫_ℝ) + ∫ x in UpperHalfPlane, g x*φ x) :
    ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x j) UpperHalfPlane := by
  obtain ⟨hG,hEq⟩ := sobolev_forcing_scalar_reduction
    (isOpen_lt continuous_const (by fun_prop)) w wF hg heq
  exact compact_graph_poisson_H2 hχ hc hu w hG hEq

end RadialPower.ProjectionBoundaryRegularity
