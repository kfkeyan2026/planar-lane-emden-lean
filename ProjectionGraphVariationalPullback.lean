import ProjectionCLMVariationalDensity
import ProjectionGraphWeakPoisson
import ProjectionGraphCoefficientField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

theorem graphCoefficientCLM_inner_eq_graphEnergy (a : ℝ) (v w : EuclideanPlane) :
    ⟪graphCoefficientCLM a v,w⟫_ℝ = euclideanGraphEnergy a v w := by
  rw [coefficientPlane_inner,(graphCoefficientCLM_coordinates a v).1,
    (graphCoefficientCLM_coordinates a v).2]
  simp only [euclideanGraphEnergy]
  ring

/-- The actual graph-coefficient CLM equation holds for every H01 test.
All coefficient bounds and the original forcing L2 membership are derived
from finite C2 compact geometry and continuous data on the bounded domain. -/
theorem compact_C2_graph_variational_poisson_pullback {Ω : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {f P : EuclideanPlane → ℝ} (hf : Continuous f) (hP : ProjectionWeak.IsH01Poisson Ω f P) :
    DeGiorgi.MemH01 (P ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω) ∧
    ∃ hu : DeGiorgi.MemW1pWitness 2 (P ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω),
      ∀ v : EuclideanPlane → ℝ, DeGiorgi.MemH01 v (euclideanGraphLift χ ⁻¹' Ω) →
        ∀ hv : DeGiorgi.MemW1pWitness 2 v (euclideanGraphLift χ ⁻¹' Ω),
          IntegrableOn (fun x => f (euclideanGraphLift χ x)*v x) (euclideanGraphLift χ ⁻¹' Ω) ∧
          IntegrableOn (fun x => ⟪graphCoefficientField χ x (hu.weakGrad x),hv.weakGrad x⟫_ℝ)
            (euclideanGraphLift χ ⁻¹' Ω) ∧
          (∫ x in euclideanGraphLift χ ⁻¹' Ω,
            ⟪graphCoefficientField χ x (hu.weakGrad x),hv.weakGrad x⟫_ℝ) =
            ∫ x in euclideanGraphLift χ ⁻¹' Ω, f (euclideanGraphLift χ x)*v x := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨K,_,hK,_,_⟩ := compact_C2_graph_slope_control hχ hc
  obtain ⟨hzero,hu,htest⟩ := graph_weak_poisson_pullback hΩ hχ₁ (fun x _ => hK (x 0)) hP
  obtain ⟨M,_,L,_,_,hM,hL,_⟩ := compact_C2_graph_coefficient_bounds hχ hc
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous
  have hsource : MemLp (fun x => f (euclideanGraphLift χ x)) 2
      (volume.restrict (euclideanGraphLift χ ⁻¹' Ω)) :=
    (ProjectionWeak.continuous_memLp_two_bounded hΩ hΩb hf).comp_measurePreserving
      (euclideanGraphLift_restrict_measurePreserving hχ₁ hΩ.measurableSet)
  refine ⟨hzero,hu,?_⟩
  apply clm_l2_forcing_extends_to_h01 hS hL.continuous (fun x _ => hM x) hsource hu
  intro φ hφ
  simpa only [graphCoefficientField,graphCoefficientCLM_inner_eq_graphEnergy] using (htest φ hφ).2.2

end RadialPower.ProjectionBoundaryGeometry
