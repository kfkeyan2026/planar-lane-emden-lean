import FinitePowerSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
noncomputable section

namespace RadialPower

def parameterPower (rho z : ℝ) : ℝ :=
  if 0 < rho then (max (1+rho*z) 0)^(1/rho) else Real.exp z

theorem parameterPower_zero (z : ℝ) : parameterPower 0 z=Real.exp z := by
  simp [parameterPower]

theorem parameterPower_eq_source {rho : ℝ} (hr : 0 < rho) (z : ℝ) :
    parameterPower rho z=powerSource (1/rho) z := by
  simp only [parameterPower,if_pos hr,powerSource,one_div,div_inv_eq_mul,mul_comm]

theorem parameterPower_nonneg (rho z : ℝ) : 0 ≤ parameterPower rho z := by
  by_cases hr : 0 < rho
  · rw [parameterPower_eq_source hr]
    exact powerSource_nonneg _ _
  · simp only [parameterPower,if_neg hr]
    exact (Real.exp_pos _).le

theorem parameterPower_le_exp {rho : ℝ} (hr : 0 ≤ rho) (z : ℝ) :
    parameterPower rho z ≤ Real.exp z := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [←h,parameterPower_zero]
  · rw [parameterPower_eq_source h]
    exact powerSource_le_exp (one_div_pos.mpr h) z

theorem parameterPower_threshold_zero {rho z : ℝ} (hr : 0 < rho)
    (hz : 1+rho*z ≤ 0) : parameterPower rho z=0 := by
  rw [parameterPower,if_pos hr,max_eq_right hz,Real.zero_rpow (ne_of_gt (one_div_pos.mpr hr))]

end RadialPower

#print axioms RadialPower.parameterPower_zero
#print axioms RadialPower.parameterPower_eq_source
#print axioms RadialPower.parameterPower_nonneg
#print axioms RadialPower.parameterPower_le_exp
#print axioms RadialPower.parameterPower_threshold_zero

