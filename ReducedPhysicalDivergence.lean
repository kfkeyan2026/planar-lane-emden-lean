import ReducedDiskDivergence
import LinearPhysicalDiskGreen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory DifferentialGeometry.Analysis
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physical_disk_divergence {F G : E → ℝ} {ξ : E} {R : ℝ}
    (hR : 0 < R)
    (hF : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 1 F x)
    (hG : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 1 G x) :
    (∫ x in Metric.closedBall ξ R,
      fderiv ℝ F x (EuclideanSpace.single 0 1) +
        fderiv ℝ G x (EuclideanSpace.single 1 1)) =
      ∫ θ in -Real.pi..Real.pi,R *
        (F (physicalCircle ξ R θ) * Real.cos θ +
          G (physicalCircle ξ R θ) * Real.sin θ) := by
  have hc : ContDiff ℝ 1 (physicalComplexChart ξ) :=
    contDiff_const.add complexPlaneIsometry.toContinuousLinearEquiv.contDiff
  have hmem z (hz : z∈Metric.closedBall (0 : ℂ) R) :
      physicalComplexChart ξ z∈Metric.closedBall ξ R := (physicalComplexChart_ball z).mpr hz
  have hh := integral_complexDivergence_closedBall hR
    (fun z hz => (hF _ (hmem z hz)).comp z hc.contDiffAt)
    (fun z hz => (hG _ (hmem z hz)).comp z hc.contDiffAt)
  rw [integral_physicalComplexChart]
  calc
    (∫ z in Metric.closedBall (0 : ℂ) R,
      fderiv ℝ F (physicalComplexChart ξ z) (EuclideanSpace.single 0 1) +
        fderiv ℝ G (physicalComplexChart ξ z) (EuclideanSpace.single 1 1)) =
      ∫ z in Metric.closedBall (0 : ℂ) R,
        complexDivergence (fun w => F (physicalComplexChart ξ w))
          (fun w => G (physicalComplexChart ξ w)) z := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro z hz
      dsimp only [complexDivergence]
      rw [fderiv_physicalComplexChart ((hF _ (hmem z hz)).differentiableAt (by norm_num)),
        fderiv_physicalComplexChart ((hG _ (hmem z hz)).differentiableAt (by norm_num))]
      congr 2 <;> ext i <;> fin_cases i <;> simp [complexPlaneIsometry]
    _ = _ := by
      apply hh.trans
      apply intervalIntegral.integral_congr
      intro θ _
      have he : Complex.polarCoord.symm (R,θ) = circleMap 0 R θ := by
        simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
      simp only [physicalCircle,he,Function.comp_apply]

end RadialPower.ReducedEquations
