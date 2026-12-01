import ProjectionCompactC1SobolevMultiplier
import ProjectionCutoffForcingL2
import ProjectionGraphCoefficientField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity

theorem finite_C2_graphCoefficient_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) :
    ContDiff ℝ 1 (graphCoefficientField χ) := by
  have ha : ContDiff ℝ 1 (fun x : EuclideanPlane => deriv χ (x 0)) :=
    hχ.deriv'.comp (by fun_prop)
  exact (contDiff_const.sub (ha.smul contDiff_const)).add ((ha.pow 2).smul contDiff_const)

theorem finite_C2_smoothGradField_contDiff {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 2 η) : ContDiff ℝ 1 (DeGiorgi.smoothGradField η) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (hη.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem graph_cutoff_coefficient_C1_compact {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (j : Fin 2) :
    ContDiff ℝ 1 (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j) ∧
      HasCompactSupport (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j) := by
  refine ⟨(contDiff_piLp 2).mp
    ((finite_C2_graphCoefficient_contDiff hχ).clm_apply (finite_C2_smoothGradField_contDiff hη)) j,?_⟩
  apply HasCompactSupport.intro hc
  intro x hx
  have hz : DeGiorgi.smoothGradField η x = 0 := by
    ext i
    simp only [DeGiorgi.smoothGradField,PiLp.toLp_apply,fderiv_of_notMem_tsupport ℝ hx,
      zero_apply,PiLp.zero_apply]
  simp only [hz,map_zero,PiLp.zero_apply]

/-- The actual localization flux has globally Sobolev components. Its
finite-C1 coefficient is derived from the C2 graph and cutoff, rather than
assuming a W12 forcing certificate or making the graph infinitely smooth. -/
theorem graph_cutoffFlux_components_memW12 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {u η : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (j : Fin 2) :
    DeGiorgi.MemW1p 2 (fun x => cutoffFlux Ω (graphCoefficientField χ) u η x j) univ := by
  obtain ⟨hcoef,hcompact⟩ := graph_cutoff_coefficient_C1_compact hχ hη hc j
  have hh := (compactC1MultiplyWitness isOpen_univ (h01ZeroWitness hΩ hu w) hcoef hcompact).memW1p
  convert! hh using 1
  funext x
  simp only [cutoffFlux,PiLp.smul_apply,smul_eq_mul]
  ring

#print axioms finite_C2_graphCoefficient_contDiff
#print axioms finite_C2_smoothGradField_contDiff
#print axioms graph_cutoff_coefficient_C1_compact
#print axioms graph_cutoffFlux_components_memW12
end RadialPower.ProjectionBoundaryGeometry
