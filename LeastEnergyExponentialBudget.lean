import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PlanarPDE.LeastEnergy

theorem real_exp_error_bound (x : ℝ) :
    |Real.exp x-1| ≤ |x| * Real.exp |x| := by
  have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  have hh' : ‖Complex.exp (x : ℂ)-1‖ ≤ ‖(x : ℂ)‖*Real.exp ‖(x : ℂ)‖ := by
    simpa using hh
  simpa only [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] using hh'

/-- Exponentiating a uniformly bounded true relative logarithmic error. -/
theorem relative_log_error_to_value {x b A r : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hlog : |Real.log (x/b)| ≤ A*r) :
    |x-b| ≤ (b*A*Real.exp A)*r := by
  have hAb : A*r ≤ A := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 hA
  have he := real_exp_error_bound (Real.log (x/b))
  rw [Real.exp_log (div_pos hx hb)] at he
  have he' : |x/b-1| ≤ (A*r)*Real.exp A := he.trans
    (mul_le_mul hlog (Real.exp_le_exp.mpr (hlog.trans hAb)) (Real.exp_pos _).le
      (mul_nonneg hA hr))
  have hid : x-b = b*(x/b-1) := by field_simp
  rw [hid,abs_mul,abs_of_pos hb]
  calc
    b*|x/b-1| ≤ b*((A*r)*Real.exp A) := mul_le_mul_of_nonneg_left he' hb.le
    _ = (b*A*Real.exp A)*r := by ring

theorem log_minimum_rate_bounds {m : ℝ} (hm : 2 ≤ m) :
    0 ≤ Real.log m/m ∧ Real.log m/m ≤ 1 := by
  have hm0 : 0 < m := by linarith
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) hm0.le,?_⟩
  apply (div_le_one hm0).mpr
  linarith [Real.log_le_sub_one_of_pos hm0]

end PlanarPDE.LeastEnergy
