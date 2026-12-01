import RadialComplexVolterra
import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- The exponential remainder estimate is global in the increment, as
required when a bounded profile is multiplied by an unbounded log weight. -/
theorem complex_exp_quadratic_remainder (z h : ℂ) :
    ‖Complex.exp (z+h)-Complex.exp z-Complex.exp z*h‖ ≤
      Real.exp (z.re+‖h‖)*‖h‖^2 := by
  have ht : ‖Complex.exp h-1-h‖ ≤ ‖h‖^2*Real.exp ‖h‖ := by
    have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp h 2
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
      Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,←sub_sub] using hh
  calc
    _ = ‖Complex.exp z*(Complex.exp h-1-h)‖ := by rw [Complex.exp_add]; congr 1; ring
    _ = Real.exp z.re*‖Complex.exp h-1-h‖ := by rw [norm_mul,Complex.norm_exp]
    _ ≤ Real.exp z.re*(‖h‖^2*Real.exp ‖h‖) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

theorem complex_exp_increment_bound (z h : ℂ) :
    ‖Complex.exp (z+h)-Complex.exp z‖ ≤ Real.exp (z.re+‖h‖)*‖h‖ := by
  have ht : ‖Complex.exp h-1‖ ≤ ‖h‖*Real.exp ‖h‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp h 1
  calc
    _ = ‖Complex.exp z*(Complex.exp h-1)‖ := by rw [Complex.exp_add]; congr 1; ring
    _ = Real.exp z.re*‖Complex.exp h-1‖ := by rw [norm_mul,Complex.norm_exp]
    _ ≤ Real.exp z.re*(‖h‖*Real.exp ‖h‖) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

/-- Pointwise Taylor control in terms of the function-space norms. The
radius-dependent weight is not assumed bounded. -/
theorem weighted_complex_exp_remainder (y h : LogProfileSpace) (r : Ici (0:ℝ))
    {u w : ℝ} (hw : 0 ≤ w) :
    ‖Complex.exp ((u:ℂ)+w*(y r+h r))-Complex.exp ((u:ℂ)+w*y r)-
        Complex.exp ((u:ℂ)+w*y r)*(w*h r)‖ ≤
      Real.exp (u+w*(‖y‖+‖h‖))*w^2*‖h‖^2 := by
  have hh := complex_exp_quadratic_remainder ((u:ℂ)+w*y r) (w*h r)
  have hrn : ‖(w:ℂ)*h r‖ ≤ w*‖h‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm r) hw
  have hre : ((u:ℂ)+w*y r).re+‖(w:ℂ)*h r‖ ≤ u+w*(‖y‖+‖h‖) := by
    have hyr := (Complex.re_le_norm (y r)).trans (y.norm_coe_le_norm r)
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left hyr hw]
  have hpow := pow_le_pow_left₀ (norm_nonneg ((w:ℂ)*h r)) hrn 2
  have hm := mul_le_mul (Real.exp_le_exp.mpr hre) hpow (sq_nonneg _) (Real.exp_pos _).le
  have he : (u:ℂ)+w*(y r+h r) = ((u:ℂ)+w*y r)+w*h r := by ring
  rw [he]
  exact hh.trans (by convert! hm using 1; ring)

end RadialShooting

#print axioms RadialShooting.complex_exp_quadratic_remainder
#print axioms RadialShooting.weighted_complex_exp_remainder
