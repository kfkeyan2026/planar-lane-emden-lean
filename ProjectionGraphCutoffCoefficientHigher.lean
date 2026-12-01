import ProjectionGraphCutoffFluxW12
import ProjectionCompactSecondOrder
import ProjectionGraphScalarForcingW12

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity

theorem finite_C3_graphCoefficient_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) :
    ContDiff ℝ 2 (graphCoefficientField χ) := by
  have ha : ContDiff ℝ 2 (fun x : EuclideanPlane => deriv χ (x 0)) :=
    hχ.deriv'.comp (by fun_prop)
  exact (contDiff_const.sub (ha.smul contDiff_const)).add ((ha.pow 2).smul contDiff_const)

theorem finite_C3_smoothGradField_contDiff {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 3 η) : ContDiff ℝ 2 (DeGiorgi.smoothGradField η) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (hη.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem graph_cutoff_coefficient_C2_compact {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 3 χ) {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 3 η) (hc : HasCompactSupport η) (j : Fin 2) :
    ContDiff ℝ 2 (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j) ∧
      HasCompactSupport (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j) := by
  exact ⟨(contDiff_piLp 2).mp
    ((finite_C3_graphCoefficient_contDiff hχ).clm_apply (finite_C3_smoothGradField_contDiff hη)) j,
    (graph_cutoff_coefficient_C1_compact (hχ.of_le (by norm_num))
      (hη.of_le (by norm_num)) hc j).2⟩

theorem graph_cutoff_flux_memW2 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) {u η : EuclideanPlane → ℝ}
    (hu : MemW2 u Ω) (hη : ContDiff ℝ 3 η) (hc : HasCompactSupport η) (j : Fin 2) :
    MemW2 (fun x => u x*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j) Ω := by
  obtain ⟨ha,hac⟩ := graph_cutoff_coefficient_C2_compact hχ hη hc j
  simpa only [mul_comm] using hu.compactC2_mul hΩ ha hac

theorem graph_cutoff_gradient_pairing_memW12 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) {G : EuclideanPlane → EuclideanPlane}
    (hG : ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => G x j) Ω) :
    DeGiorgi.MemW1p 2
      (fun x => ⟪graphCoefficientField χ x (G x),DeGiorgi.smoothGradField η x⟫_ℝ) Ω := by
  have ha (j : Fin 2) := graph_cutoff_coefficient_C1_compact hχ hη hc j
  let w0 := compactC1MultiplyWitness hΩ (hG 0).someWitness (ha 0).1 (ha 0).2
  let w1 := compactC1MultiplyWitness hΩ (hG 1).someWitness (ha 1).1 (ha 1).2
  convert! (w0.add w1).memW1p using 1
  funext x
  rw [graphCoefficientField_inner_symmetric,coefficientPlane_inner]
  change G x 0*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 0+
    G x 1*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 1 = _
  ring

theorem graph_cutoff_gradient_pairing_memW2 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 3 η) (hc : HasCompactSupport η) {G : EuclideanPlane → EuclideanPlane}
    (hG : ∀ j : Fin 2, MemW2 (fun x => G x j) Ω) :
    MemW2 (fun x => ⟪graphCoefficientField χ x (G x),DeGiorgi.smoothGradField η x⟫_ℝ) Ω := by
  have ha (j : Fin 2) := graph_cutoff_coefficient_C2_compact hχ hη hc j
  have h0 := (hG 0).compactC2_mul hΩ (ha 0).1 (ha 0).2
  have h1 := (hG 1).compactC2_mul hΩ (ha 1).1 (ha 1).2
  convert! h0.add h1 using 1
  funext x
  rw [graphCoefficientField_inner_symmetric,coefficientPlane_inner]
  change G x 0*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 0+
    G x 1*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 1 = _
  ring

end RadialPower.ProjectionBoundaryGeometry
