import GreenQuotientKernelMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Real Metric

namespace PlanarPDE.GreenQuotient

def logKernel (D : ℝ) : Plane → ℝ :=
  (ball 0 D).indicator (fun x => log (D/‖x‖) / (2*Real.pi))

theorem log_ratio_nonneg {D : ℝ} (_hD : 0 < D) {x : Plane}
    (hx : x ∈ ball 0 D) : 0 ≤ log (D/‖x‖) := by
  by_cases hz : x = 0
  · simp [hz]
  · exact log_nonneg ((one_le_div (norm_pos_iff.mpr hz)).mpr
      (mem_ball_zero_iff.mp hx).le)

theorem logKernel_nonneg {D : ℝ} (hD : 0 < D) (x : Plane) :
    0 ≤ logKernel D x := by
  by_cases hx : x ∈ ball 0 D
  · simpa only [logKernel, indicator_of_mem hx] using
      div_nonneg (log_ratio_nonneg hD hx) (by positivity : 0 ≤ 2*Real.pi)
  · simp only [logKernel, indicator_of_notMem hx, le_refl]

theorem logKernel_eq_positive_part {D : ℝ} (hD : 0 < D) (x : Plane) :
    logKernel D x = max (log (D/‖x‖)) 0 / (2*Real.pi) := by
  by_cases hx : x ∈ ball 0 D
  · simp only [logKernel, indicator_of_mem hx, max_eq_left (log_ratio_nonneg hD hx)]
  · have hn : D ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball_zero_iff] using hx)
    have hlog : log (D/‖x‖) ≤ 0 :=
      log_nonpos (div_nonneg hD.le (norm_nonneg _))
        ((div_le_one (hD.trans_le hn)).mpr hn)
    simp only [logKernel, indicator_of_notMem hx, max_eq_right hlog, zero_div]

theorem logKernel_measurable (D : ℝ) : Measurable (logKernel D) := by
  exact (((measurable_const.div continuous_norm.measurable).log).div_const
    (2*Real.pi)).indicator measurableSet_ball

theorem logKernel_power_integral {D h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    Integrable (fun x : Plane => ‖logKernel D x‖^h) ∧
      (∫ x : Plane, ‖logKernel D x‖^h) =
        Real.pi * D^2 * Gamma (h+1) / (4*Real.pi)^h := by
  have heq : (fun x : Plane => ‖logKernel D x‖^h) =
      (ball 0 D).indicator (fun x => (log (D/‖x‖))^h / (2*Real.pi)^h) := by
    funext x
    by_cases hx : x ∈ ball 0 D
    · simp only [logKernel, indicator_of_mem hx]
      rw [Real.norm_of_nonneg (div_nonneg (log_ratio_nonneg hD hx)
        (by positivity : 0 ≤ 2*Real.pi))]
      exact div_rpow (log_ratio_nonneg hD hx) (by positivity) h
    · simp only [logKernel, indicator_of_notMem hx, norm_zero, zero_rpow hh.ne']
  obtain ⟨hi, hv⟩ := logarithmic_disk_moment_exact hD hh
  rw [heq]
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr
    (hi.div_const ((2*Real.pi)^h)), ?_⟩
  rw [integral_indicator measurableSet_ball, integral_div, hv]
  have he : (4*Real.pi)^h = (2:ℝ)^h * (2*Real.pi)^h := by
    rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
    congr 1
    ring
  rw [he, rpow_add (by norm_num : (0:ℝ) < 2), rpow_one]
  field_simp

theorem logKernel_memLp {D h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    MemLp (logKernel D) (ENNReal.ofReal h) volume := by
  apply (integrable_norm_rpow_iff (logKernel_measurable D).aestronglyMeasurable
    (by simp [hh]) (by simp)).mp
  simpa only [ENNReal.toReal_ofReal hh.le] using (logKernel_power_integral hD hh).1

theorem logKernel_lpNorm {D h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    lpNorm (logKernel D) (ENNReal.ofReal h) volume =
      (Real.pi * D^2 * Gamma (h+1))^(1/h) / (4*Real.pi) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hh]) (by simp)
    (logKernel_measurable D).aestronglyMeasurable, ENNReal.toReal_ofReal hh.le,
    (logKernel_power_integral hD hh).2]
  rw [div_rpow (by positivity : 0 ≤ Real.pi * D^2 * Gamma (h+1))
    (by positivity : 0 ≤ (4*Real.pi)^h), ← rpow_mul (by positivity : 0 ≤ 4*Real.pi),
    mul_inv_cancel₀ hh.ne', rpow_one, one_div]

end PlanarPDE.GreenQuotient
