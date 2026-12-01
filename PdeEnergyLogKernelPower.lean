import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
namespace PlanarPDE

/-- A real moment is controlled by one exponential moment, uniformly in
the real exponent. This avoids any asymptotic Gamma-function estimate. -/
theorem rpow_le_exponential_moment {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    t^s ≤ s^s*Real.exp t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [Real.zero_rpow hs.ne']
    positivity
  have hlog := Real.log_le_self (div_nonneg ht.le hs.le)
  rw [Real.log_div ht.ne' hs.ne'] at hlog
  have hm := mul_le_mul_of_nonneg_right hlog hs.le
  rw [div_mul_cancel₀ t hs.ne'] at hm
  rw [Real.rpow_def_of_pos ht,Real.rpow_def_of_pos hs,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem log_ratio_rpow_bound {D d s : ℝ} (hd : 0 < d) (hdD : d ≤ D) (hs : 0 < s) :
    (Real.log (D/d))^s ≤ s^s*(D/d) := by
  have hD : 0 < D := lt_of_lt_of_le hd hdD
  have hr : 1 ≤ D/d := (le_div_iff₀ hd).mpr (by simpa using hdD)
  have hh := rpow_le_exponential_moment (Real.log_nonneg hr) hs
  simpa only [Real.exp_log (div_pos hD hd)] using hh

end PlanarPDE
