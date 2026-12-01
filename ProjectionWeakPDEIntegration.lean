import ProjectionWeakDivergenceDerivative
import ProjectionSobolevForcingDensity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem inner_L2_integrable {μ : Measure E} {F G : E → E}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => ⟪F x,G x⟫_ℝ) μ := by
  apply (hF.norm.integrable_mul hG.norm).mono'
    (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
  exact .of_forall (fun x => norm_inner_le_norm _ _)

theorem integral_inner_smoothGrad_eq_sum {Ω : Set E} {F : E → E}
    (hF : ∀ j : Fin 2, MemLp (fun x => F x j) 2 (volume.restrict Ω))
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x in Ω, ⟪F x,DeGiorgi.smoothGradField φ x⟫_ℝ) =
      ∑ j : Fin 2, ∫ x in Ω, F x j*(fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
  have hi (j : Fin 2) : Integrable
      (fun x => F x j*(fderiv ℝ φ x) (EuclideanSpace.single j 1)) (volume.restrict Ω) :=
    divergence_test_product_integrable (hF j)
      (divergence_test_partial_properties hφ hc j).1
      (divergence_test_partial_properties hφ hc j).2.1
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
    DeGiorgi.smoothGradField]
  simp_rw [mul_comm ((fderiv ℝ φ _) _)]
  exact integral_finsetSum _ (fun j _ => hi j)

end RadialPower.ProjectionBoundaryRegularity
