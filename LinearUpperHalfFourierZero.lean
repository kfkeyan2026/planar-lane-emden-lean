import LinearUpperHalfIntegralZero
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
namespace RadialPower.ProjectedLinear

/-- Negative Fourier frequencies vanish for an actual integrable analytic
upper-half-plane boundary function with second-order decay. -/
theorem upper_half_negative_frequency_integral_zero {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 ≤ z.im})
    (hi : Integrable (fun x : ℝ => F (x : ℂ)))
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖z‖^2*‖F z‖ ≤ M)
    {a : ℝ} (ha : a ≤ 0) :
    (∫ x : ℝ, F (x : ℂ)*Complex.exp (-Complex.I*(a : ℂ)*(x : ℂ))) = 0 := by
  let G : ℂ → ℂ := fun z => F z*Complex.exp (-Complex.I*(a : ℂ)*z)
  have hG : AnalyticOnNhd ℂ G {z : ℂ | 0 ≤ z.im} :=
    hF.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  have he (z : ℂ) (hz : 0 ≤ z.im) :
      ‖Complex.exp (-Complex.I*(a : ℂ)*z)‖ ≤ 1 := by
    have hr : (-Complex.I*(a : ℂ)*z).re = a*z.im := by
      simp [Complex.mul_re,Complex.mul_im]
    rw [Complex.norm_exp,hr]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha hz)
  have hc : Continuous (fun x : ℝ => G (x : ℂ)) :=
    hG.continuousOn.comp_continuous Complex.continuous_ofReal (fun x => by simp)
  have hGi : Integrable (fun x : ℝ => G (x : ℂ)) := by
    apply hi.norm.mono' hc.aestronglyMeasurable
    filter_upwards [] with x
    change ‖F (x : ℂ)*Complex.exp (-Complex.I*(a : ℂ)*(x : ℂ))‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (he (x : ℂ) (by simp))
  apply upper_half_integral_eq_zero hG hGi hM
  intro z hz
  have hn : ‖G z‖ ≤ ‖F z‖ := by
    dsimp [G]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (he z hz)
  exact (mul_le_mul_of_nonneg_left hn (sq_nonneg ‖z‖)).trans (hb z hz)

end RadialPower.ProjectedLinear
