import ProjectionGraphCutoffCoefficientHigher

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set
open scoped Topology
namespace RadialPower.ProjectionBoundaryGeometry

theorem finite_C4_graphCoefficient_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) :
    ContDiff ℝ 3 (graphCoefficientField χ) := by
  have ha : ContDiff ℝ 3 (fun x : EuclideanPlane => deriv χ (x 0)) :=
    hχ.deriv'.comp (by fun_prop)
  exact (contDiff_const.sub (ha.smul contDiff_const)).add ((ha.pow 2).smul contDiff_const)

theorem finite_C4_smoothGradField_contDiff {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 4 η) : ContDiff ℝ 3 (DeGiorgi.smoothGradField η) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (hη.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem graph_cutoff_coefficient_C3_compact {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 4 η) (hc : HasCompactSupport η) (j : Fin 2) :
    ContDiff ℝ 3 (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j) ∧
      HasCompactSupport (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j) := by
  exact ⟨(contDiff_piLp 2).mp
    ((finite_C4_graphCoefficient_contDiff hχ).clm_apply (finite_C4_smoothGradField_contDiff hη)) j,
    (graph_cutoff_coefficient_C1_compact (hχ.of_le (by norm_num))
      (hη.of_le (by norm_num)) hc j).2⟩

end RadialPower.ProjectionBoundaryGeometry
