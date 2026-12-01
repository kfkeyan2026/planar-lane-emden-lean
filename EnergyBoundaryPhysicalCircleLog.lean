import EnergyBoundaryCircleLog
import LinearPhysicalDiskGreen

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.EnergyBoundary
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physical_chart_log_distance (ξ z : E) (w : ℂ) :
    Real.log ‖physicalComplexChart ξ w-z‖ =
      Real.log ‖w-complexPlaneIsometry.symm (z-ξ)‖ := by
  have he : physicalComplexChart ξ w-z =
      complexPlaneIsometry (w-complexPlaneIsometry.symm (z-ξ)) := by
    simp only [physicalComplexChart,map_sub,LinearIsometryEquiv.apply_symm_apply]
    abel
  rw [he,complexPlaneIsometry.norm_map]

theorem physical_circle_log_average (ξ z : E) {R : ℝ} (hR : 0<R) :
    (∫θ in -Real.pi..Real.pi,Real.log ‖physicalCircle ξ R θ-z‖)/(2*Real.pi)=
      Real.log (max R ‖ξ-z‖) := by
  let f : ℂ→ℝ := fun w=>Real.log ‖physicalComplexChart ξ w-z‖
  have he : f=(fun w=>Real.log ‖w-complexPlaneIsometry.symm (z-ξ)‖) :=
    funext (physical_chart_log_distance ξ z)
  have hm : Real.circleAverage f 0 R = Real.log (max R ‖ξ-z‖) := by
    rw [he,actual_circle_log_average 0 _ hR]
    simp only [zero_sub,norm_neg,complexPlaneIsometry.symm.norm_map,norm_sub_rev]
  have hi : Real.circleAverage f 0 R =
      (∫θ in -Real.pi..Real.pi, f (circleMap 0 R θ))/(2*Real.pi) := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi)]
    rw [intervalIntegral.integral_comp_add_right (fun t=>f (circleMap 0 R t)) (-Real.pi)]
    have hpi : 2*Real.pi+-Real.pi=Real.pi := by ring
    simp only [zero_add,hpi,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [hi] at hm
  convert hm using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hc : Complex.polarCoord.symm (R,θ)=circleMap 0 R θ := by
    simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
  simp only [physicalCircle,hc,f]

end PlanarPDE.EnergyBoundary
