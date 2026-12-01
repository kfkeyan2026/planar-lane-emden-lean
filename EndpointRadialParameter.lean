import EndpointRadialBounds
import RadialShootingParameterEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace EndpointRadial

lemma scaled_exp_difference {tau sigma x y : ℝ} (htau : 0 ≤ tau)
    (hx : x ≤ 0) (hy : y ≤ 0) :
    |tau*Real.exp x-sigma*Real.exp y| ≤ tau*|x-y|+|tau-sigma| := by
  have he : |Real.exp x-Real.exp y| ≤ |x-y| := by
    simpa only [Real.exp_zero,one_mul] using exp_difference_le hx hy
  calc
    _ = |tau*(Real.exp x-Real.exp y)+(tau-sigma)*Real.exp y| := by congr 1; ring
    _ ≤ |tau*(Real.exp x-Real.exp y)|+|(tau-sigma)*Real.exp y| := abs_add_le _ _
    _ = tau*|Real.exp x-Real.exp y|+|tau-sigma| * Real.exp y := by
      rw [abs_mul,abs_mul,abs_of_nonneg htau,abs_of_pos (Real.exp_pos y)]
    _ ≤ tau*|x-y|+|tau-sigma| := by
      have hh := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hy) (abs_nonneg (tau-sigma))
      nlinarith [mul_le_mul_of_nonneg_left he htau]

/-- Quantitative dependence of actual solutions, valid down to tau=0. -/
theorem solution_parameter_bound {tau sigma T r : ℝ}
    (a : Solution tau) (b : Solution sigma) (htau : 0 ≤ tau) (hsigma : 0 ≤ sigma)
    (hT : tau ≤ T) (hr : 0 ≤ r) :
    |a.z r-b.z r|+|a.w r-b.w r| ≤ r^2*Real.exp ((1+T)*r^2)*|tau-sigma| := by
  have hc : 0 ≤ 1+T := by linarith
  have hh := pair_forcing_bound (a.equation_z.sub b.equation_z)
    (a.equation_w.sub b.equation_w) hc (abs_nonneg (tau-sigma)) hr (fun t ht => ?_)
  · simp only [a.initial_z,b.initial_z,a.initial_w,b.initial_w,sub_self,abs_zero,add_zero,zero_add] at hh
    convert! hh using 1
    ring
  · simp only [neg_sub_neg,abs_sub_comm (Real.exp (b.w t)),
      abs_sub_comm (sigma*Real.exp (b.z t))]
    have he : |Real.exp (a.w t)-Real.exp (b.w t)| ≤ |a.w t-b.w t| := by
      simpa only [Real.exp_zero,one_mul] using
        exp_difference_le (a.central_bounds htau t ht.1).2 (b.central_bounds hsigma t ht.1).2
    have hf := scaled_exp_difference (sigma:=sigma) htau
      (a.central_bounds htau t ht.1).1 (b.central_bounds hsigma t ht.1).1
    have hmul := mul_le_mul_of_nonneg_right hT (abs_nonneg (a.z t-b.z t))
    have hz := abs_nonneg (a.z t-b.z t)
    have hw := abs_nonneg (a.w t-b.w t)
    have hTw := mul_nonneg (htau.trans hT) hw
    nlinarith

theorem solution_parameter_uniform_bound {tau sigma T R : ℝ}
    (a : Solution tau) (b : Solution sigma) (htau : 0 ≤ tau) (hsigma : 0 ≤ sigma)
    (hT : tau ≤ T) (hR : 0 ≤ R) :
    ∀ r ∈ Icc 0 R,
      |a.z r-b.z r|+|a.w r-b.w r| ≤ R^2*Real.exp ((1+T)*R^2)*|tau-sigma| := by
  intro r hr
  apply (solution_parameter_bound a b htau hsigma hT hr.1).trans
  have hsq : r^2 ≤ R^2 := by nlinarith [hr.1,hr.2]
  have hc : 0 ≤ 1+T := by linarith
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hc)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hsq he (Real.exp_pos _).le (sq_nonneg R)) (abs_nonneg _)

end EndpointRadial

#print axioms EndpointRadial.scaled_exp_difference
#print axioms EndpointRadial.solution_parameter_bound
#print axioms EndpointRadial.solution_parameter_uniform_bound
