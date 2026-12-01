import LinearUpperHalfFourierZero
import LinearCauchyZeroMeanDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
namespace RadialPower.ProjectedLinear

theorem integrable_boundary_of_square_weighted_bound {F : ℂ → ℂ}
    (hc : Continuous (fun x : ℝ => F (x : ℂ))) {C : ℝ}
    (hb : ∀ x : ℝ, (1+‖(x : ℂ)‖)^2*‖F (x : ℂ)‖ ≤ C) :
    Integrable (fun x : ℝ => F (x : ℂ)) := by
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  filter_upwards [] with x
  change ‖F (x : ℂ)‖ ≤ C*(1+x^2)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1+x^2)).2
  have hbase : 1+x^2 ≤ (1+‖(x : ℂ)‖)^2 := by
    simp only [Complex.norm_real,Real.norm_eq_abs]
    nlinarith [abs_nonneg x,sq_abs x]
  have hh := mul_le_mul_of_nonneg_right hbase (norm_nonneg (F (x : ℂ)))
  nlinarith [hb x]

/-- For the actual Cauchy transform, source zero mass derives both the
boundary integrability and the vanishing of every negative frequency. -/
theorem shiftedCauchyTransform_zero_mean_negative_frequency {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hz : (∫ t : ℝ, f t) = 0) {y : ℝ} (hy : 0 < y) {a : ℝ} (ha : a ≤ 0) :
    Integrable (fun x : ℝ => shiftedCauchyTransform f y (x : ℂ)) ∧
    (∫ x : ℝ, shiftedCauchyTransform f y (x : ℂ)*
      Complex.exp (-Complex.I*(a : ℂ)*(x : ℂ))) = 0 := by
  obtain ⟨C,hC,hb⟩ := shiftedCauchyTransform_zero_mean_weighted_bound hf hfc hz hy
  have hF := shiftedCauchyTransform_analyticOnNhd hf hfc hy
  have hc : Continuous (fun x : ℝ => shiftedCauchyTransform f y (x : ℂ)) :=
    hF.continuousOn.comp_continuous Complex.continuous_ofReal (fun x => by simp)
  have hi := integrable_boundary_of_square_weighted_bound hc (fun x => hb (x : ℂ) (by simp))
  refine ⟨hi,upper_half_negative_frequency_integral_zero hF hi hC.le ?_ ha⟩
  intro z hzim
  have hs : ‖z‖^2 ≤ (1+‖z‖)^2 := by nlinarith [norm_nonneg z]
  exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (hb z hzim)

end RadialPower.ProjectedLinear
