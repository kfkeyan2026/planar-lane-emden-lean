import PowerParameterDefinition
import Mathlib.Algebra.Order.Ring.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology
noncomputable section

namespace RadialPower

theorem far_inverse_parameter_bound {rho z : ℝ} (hr : 0 < rho)
    (ha : 1+rho*z ≤ 1/2) : rho⁻¹ ≤ 2*|z| := by
  have hz : z < 0 := by nlinarith
  rw [abs_of_neg hz,← one_div]
  apply (div_le_iff₀ hr).mpr
  nlinarith

theorem far_exponential_absorb (m : ℕ) {rho z zeta : ℝ}
    (hr : 0 < rho) (hzeta : zeta ≤ 1)
    (hm : (m:ℝ)*rho ≤ zeta) (ha : 0 < 1+rho*z) (ha1 : 1+rho*z ≤ 1) :
    Real.exp (Real.log (1+rho*z)*rho⁻¹)*((1+rho*z)⁻¹)^m ≤
      Real.exp ((1-zeta)*z) := by
  let a := 1+rho*z
  have he : Real.exp (Real.log a*rho⁻¹)*(a⁻¹)^m = a^(rho⁻¹-(m:ℝ)) := by
    rw [Real.rpow_sub ha,Real.rpow_natCast,Real.rpow_def_of_pos ha]
    simp only [inv_pow,div_eq_mul_inv]
    rfl
  rw [show 1+rho*z=a from rfl,he]
  have hexp : (1-zeta)/rho ≤ rho⁻¹-(m:ℝ) := by
    apply (div_le_iff₀ hr).mpr
    have hri : rho⁻¹*rho=1 := inv_mul_cancel₀ hr.ne'
    nlinarith
  refine (Real.rpow_le_rpow_of_exponent_ge ha ha1 hexp).trans ?_
  rw [Real.rpow_def_of_pos ha]
  apply Real.exp_le_exp.mpr
  have hl := Real.log_le_sub_one_of_pos ha
  have hn : 0 ≤ (1-zeta)/rho := div_nonneg (by linarith) hr.le
  have hh := mul_le_mul_of_nonneg_right hl hn
  have hid : (a-1)*((1-zeta)/rho)=(1-zeta)*z := by dsimp [a]; field_simp; ring
  exact hh.trans_eq hid

theorem polynomial_one_add_abs_bound (M : ℕ) (z : ℝ) :
    (1+|z|)^M ≤ (2:ℝ)^M*(1+|z|^M) := by
  have h := add_pow_le (show (0:ℝ)≤1 by norm_num) (abs_nonneg z) M
  simp only [one_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (by positivity))

end RadialPower

#print axioms RadialPower.far_exponential_absorb
