import ProjectionGraphCutoffFluxW12

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity

theorem graphCoefficientField_inner_symmetric (χ : ℝ → ℝ)
    (x v z : EuclideanPlane) :
    ⟪graphCoefficientField χ x v,z⟫_ℝ = ⟪v,graphCoefficientField χ x z⟫_ℝ := by
  simp only [graphCoefficientField,coefficientPlane_inner,graphCoefficientCLM_coordinates]
  ring

/-- The actual scalar localization forcing has W12 regularity after the
gradient components have genuine W12 regularity. No zero trace of the
gradient or ambient Sobolev regularity of its zero extension is assumed. -/
theorem graph_cutoff_scalar_forcing_memW12 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {η f : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hf : DeGiorgi.MemW1p 2 f Ω) {G : EuclideanPlane → EuclideanPlane}
    (hG : ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => G x j) Ω) :
    DeGiorgi.MemW1p 2
      (fun x => η x*f x-⟪graphCoefficientField χ x (G x),DeGiorgi.smoothGradField η x⟫_ℝ) Ω := by
  have hcoef (j : Fin 2) := graph_cutoff_coefficient_C1_compact hχ hη hc j
  let wf := compactC1MultiplyWitness hΩ hf.someWitness (hη.of_le (by norm_num)) hc
  let w0 := compactC1MultiplyWitness hΩ (hG 0).someWitness (hcoef 0).1 (hcoef 0).2
  let w1 := compactC1MultiplyWitness hΩ (hG 1).someWitness (hcoef 1).1 (hcoef 1).2
  convert! (wf.add ((w0.add w1).smul (-1))).memW1p using 1
  funext x
  rw [graphCoefficientField_inner_symmetric,coefficientPlane_inner]
  change η x*f x-(G x 0*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 0+
    G x 1*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 1) = _
  ring

end RadialPower.ProjectionBoundaryGeometry
