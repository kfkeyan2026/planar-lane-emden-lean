import ProjectionEuclideanGraphTransport

set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

theorem euclideanGraphFlatten_eq_lift_neg (ψ : ℝ → ℝ) :
    euclideanGraphFlatten ψ = euclideanGraphLift (fun t => -ψ t) := by
  funext x
  ext i
  fin_cases i
  · rfl
  · change x 1 - ψ (x 0) = x 1 + -ψ (x 0)
    ring

/-- A genuine graph homeomorphism has bounded inverse image of a bounded
domain, derived using its continuous inverse on the compact closure. -/
theorem euclideanGraphLift_preimage_bounded {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {Ω : Set EuclideanPlane} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (euclideanGraphLift ψ ⁻¹' Ω) := by
  have hi : Continuous (euclideanGraphFlatten ψ) := by
    rw [euclideanGraphFlatten_eq_lift_neg]
    exact (euclideanGraphLift_contDiff hψ.neg).continuous
  apply (hΩ.isCompact_closure.image hi).isBounded.subset
  intro x hx
  refine ⟨euclideanGraphLift ψ x,subset_closure hx,?_⟩
  exact (euclideanGraphLift_inverse ψ).1 x

end RadialPower.ProjectionBoundaryGeometry
