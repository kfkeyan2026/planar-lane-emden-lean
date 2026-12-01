import ProjectionRigidSobolev
import ProjectionSobolevSecondOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two genuine Sobolev orders survive an arbitrary rigid chart. -/
theorem memW2_comp_chart (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} {u : E → ℝ} (hu : MemW2 u Ω) :
    MemW2 (u ∘ chart e a) ((chart e a) ⁻¹' Ω) := by
  obtain ⟨w, hw⟩ := hu
  refine ⟨pullbackWitness e a w, ?_⟩
  intro i
  let w₀ := pullbackWitness e a (hw 0).someWitness
  let w₁ := pullbackWitness e a (hw 1).someWitness
  have hh := ((w₀.smul (e.symm (EuclideanSpace.single 0 1) i)).add
    (w₁.smul (e.symm (EuclideanSpace.single 1 1) i))).memW1p
  convert hh using 1
  funext x
  exact rotated_component_eq e (w.weakGrad (chart e a x)) i

/-- Return along the inverse rigid chart, retaining the same underlying function. -/
theorem memW2_comp_chart_symm (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} {u : E → ℝ} (hu : MemW2 u Ω) :
    MemW2 (u ∘ (chart e a).symm) ((chart e a).symm ⁻¹' Ω) := by
  have he : chart e.symm (-e.symm a) = (chart e a).symm := by
    ext x
    simp [chart_apply, chart_symm_apply, sub_eq_add_neg]
  rw [← he]
  exact memW2_comp_chart e.symm (-e.symm a) hu

end RadialPower.ProjectionBoundaryGeometry.Rigid
