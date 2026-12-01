import ProjectionBoundaryCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionSpatial

/-- A globally smooth lifting of the actual logarithmic Green boundary datum. -/
def logBoundaryDatum (ξ : Plane) (d : ℝ) (hd : 0 < d) (x : Plane) : ℝ :=
  exteriorCutoff ξ d hd x * (-Real.log ‖x-ξ‖/(2*Real.pi))

theorem logBoundaryDatum_contDiff (ξ : Plane) {d : ℝ} (hd : 0 < d)
    (n : ℕ∞) : ContDiff ℝ n (logBoundaryDatum ξ d hd) := by
  apply exterior_product_contDiff hd
  intro x hx
  have hne : x-ξ ≠ 0 := sub_ne_zero.mpr hx
  have hnorm : ContDiffAt ℝ n (fun y : Plane => ‖y-ξ‖) x :=
    (contDiffAt_norm ℝ hne).comp x (contDiffAt_id.sub contDiffAt_const)
  exact (hnorm.log (norm_ne_zero_iff.mpr hne)).neg.div_const (2*Real.pi)

theorem logBoundaryDatum_eq_on_boundary {Ω : Set Plane} (hΩ : IsOpen Ω)
    {ξ : Plane} {d : ℝ} (hd : 0 < d) (hball : Metric.ball ξ d ⊆ Ω) :
    EqOn (logBoundaryDatum ξ d hd)
      (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) := by
  intro x hx
  have h := exterior_product_eq_on_boundary hΩ hd hball
    (fun y => -Real.log ‖y-ξ‖/(2*Real.pi)) hx
  simpa only [logBoundaryDatum,one_div,Real.log_inv] using h

end RadialPower.ProjectionSpatial

#print axioms RadialPower.ProjectionSpatial.logBoundaryDatum_contDiff
#print axioms RadialPower.ProjectionSpatial.logBoundaryDatum_eq_on_boundary
