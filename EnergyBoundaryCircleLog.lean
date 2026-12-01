import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory Real
open scoped Topology

namespace PlanarPDE.EnergyBoundary

theorem actual_circle_log_integrable (c z : Complex) (R : Real) :
    CircleIntegrable (fun x : Complex => Real.log ‖x - z‖) c R := by
  exact circleIntegrable_log_norm_sub_const R

theorem actual_circle_log_average (c z : Complex) {R : Real} (hR : 0 < R) :
    Real.circleAverage (fun x : Complex => Real.log ‖x - z‖) c R =
      Real.log (max R ‖c - z‖) := by
  by_cases hle : ‖c - z‖ ≤ R
  · rw [max_eq_left hle]
    apply circleAverage_log_norm_sub_const_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_eq_norm']
    simpa only [abs_of_pos hR] using hle
  · have hgt : R < ‖c - z‖ := lt_of_not_ge hle
    have hn : 0 < ‖c - z‖ := lt_trans hR hgt
    have hs : 0 < R⁻¹ * ‖c - z‖ := mul_pos (inv_pos.mpr hR) hn
    have hcancel : R * (R⁻¹ * ‖c - z‖) = ‖c - z‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hR), one_mul]
    have hsge : 1 ≤ R⁻¹ * ‖c - z‖ := by
      nlinarith
    rw [max_eq_right (le_of_lt hgt),
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (ne_of_gt hR),
      posLog_eq_log (by simpa only [abs_of_pos hs] using hsge),
      Real.log_mul (inv_ne_zero (ne_of_gt hR)) (ne_of_gt hn),
      Real.log_inv]
    ring

theorem actual_circle_log_kernel_bound (c z : Complex) {R D : Real}
    (hR : 0 < R) (_hD : 0 < D) :
    CircleIntegrable
        (fun x : Complex => Real.log D - Real.log ‖x - z‖) c R ∧
      Real.circleAverage
          (fun x : Complex => Real.log D - Real.log ‖x - z‖) c R ≤
        Real.log D - Real.log R := by
  clear _hD
  have hc : CircleIntegrable (fun _ : Complex => Real.log D) c R :=
    circleIntegrable_const (Real.log D) c R
  have hl : CircleIntegrable (fun x : Complex => Real.log ‖x - z‖) c R :=
    actual_circle_log_integrable c z R
  constructor
  · change CircleIntegrable
      ((fun _ : Complex => Real.log D) -
        (fun x : Complex => Real.log ‖x - z‖)) c R
    exact hc.sub hl
  · change Real.circleAverage
        ((fun _ : Complex => Real.log D) -
          (fun x : Complex => Real.log ‖x - z‖)) c R ≤
      Real.log D - Real.log R
    rw [circleAverage_sub hc hl, circleAverage_const,
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (ne_of_gt hR)]
    have hp : 0 ≤ Real.posLog (R⁻¹ * ‖c - z‖) := Real.posLog_nonneg
    linarith

end PlanarPDE.EnergyBoundary
