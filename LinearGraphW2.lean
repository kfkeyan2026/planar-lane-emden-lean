import LinearGraphW12
import LinearRigidW2
import ProjectionClassicalChartTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Restriction preserves the same genuine second weak derivatives. -/
theorem memW2_mono_domain {Ω U : Set E} (hU : IsOpen U) (hsub : U ⊆ Ω)
    {u : E → ℝ} (hu : MemW2 u Ω) : MemW2 u U := by
  obtain ⟨w, hw⟩ := hu
  exact ⟨w.restrict hU hsub, fun j => ((hw j).someWitness.restrict hU hsub).memW1p⟩

/-- A finite C2 graph coordinate change preserves two actual Sobolev orders. -/
theorem memW2_graph_pullback {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (hu : MemW2 u Ω) :
    MemW2 (u ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω) := by
  obtain ⟨w, hw⟩ := hu
  let w₀ := graphW12Witness hΩ hχ hc (hw 0).someWitness
  let w₁ := graphW12Witness hΩ hχ hc (hw 1).someWitness
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous
  refine ⟨graphW12Witness hΩ hχ hc w, ?_⟩
  intro i
  fin_cases i
  · exact (w₀.add (coordinateCompactC1MultiplyWitness hS w₁ hχ.deriv' hc.deriv 0)).memW1p
  · exact w₁.memW1p

theorem memW2_graph_flatten {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (hu : MemW2 u Ω) :
    MemW2 (u ∘ euclideanGraphFlatten χ) (euclideanGraphFlatten χ ⁻¹' Ω) := by
  rw [euclideanGraphFlatten_eq_lift_neg]
  exact memW2_graph_pullback hΩ hχ.neg hc.neg hu

/-- The original physical representative is obtained through the actual inverse
oriented graph chart; both weak derivative orders are transported. -/
theorem memW2_oriented_graph_return (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} (hΩ : IsOpen Ω) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (hu : MemW2 u Ω) :
    let T := ClassicalBridge.orientedGraphChart e a (hχ.of_le (by norm_num))
    MemW2 (u ∘ T.symm) (T.symm ⁻¹' Ω) := by
  have ht := Rigid.memW2_comp_chart_symm e a (memW2_graph_flatten hΩ hχ hc hu)
  exact ht

end RadialPower.ProjectionBoundaryGeometry
