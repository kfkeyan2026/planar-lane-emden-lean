import LinearCauchyTransformDecay
import LinearRealLineConjugateEven
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- Inverse-distance decay gives all even boundary moments and the actual
decay condition needed for the Cauchy-Goursat power integral. -/
theorem upper_half_even_integrable_of_weighted_bound (n : ℕ) (hn : 1 ≤ n)
    {F : ℂ → ℂ} (hc : Continuous (fun x : ℝ => F (x : ℂ)))
    {C : ℝ} (_hC : 0 < C)
    (hb : ∀ z : ℂ, 0 ≤ z.im → (1+‖z‖)*‖F z‖ ≤ C) :
    Integrable (fun x : ℝ => ‖F (x : ℂ)‖^(2*n)) ∧
    ∀ z : ℂ, 0 ≤ z.im → ‖z‖^2*‖F z‖^(2*n) ≤ C^(2*n) := by
  have hpow (z : ℂ) (hz : 0 ≤ z.im) :
      (1+‖z‖)^(2*n)*‖F z‖^(2*n) ≤ C^(2*n) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hb z hz) _
  have htwo (z : ℂ) : (1+‖z‖)^2 ≤ (1+‖z‖)^(2*n) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)
  have hdom (x : ℝ) : ‖F (x : ℂ)‖^(2*n) ≤ C^(2*n)*(1+x^2)⁻¹ := by
    have hx : 0 ≤ (x : ℂ).im := by simp
    have hb0 := hpow (x : ℂ) hx
    have h2 := htwo (x : ℂ)
    have hbase : 1+x^2 ≤ (1+‖(x : ℂ)‖)^2 := by
      simp only [Complex.norm_real,Real.norm_eq_abs]
      nlinarith [abs_nonneg x,sq_abs x]
    have hh := mul_le_mul_of_nonneg_right (hbase.trans h2)
      (pow_nonneg (norm_nonneg (F (x : ℂ))) (2*n))
    have hbound : ‖F (x : ℂ)‖^(2*n)*(1+x^2) ≤ C^(2*n) := by nlinarith
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < 1+x^2)).2 hbound
  refine ⟨?_,?_⟩
  · apply (integrable_inv_one_add_sq.const_mul (C^(2*n))).mono' (hc.norm.pow _).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖F (x : ℂ)‖^(2*n)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom x
  · intro z hz
    have hbase : ‖z‖^2 ≤ (1+‖z‖)^2 := by nlinarith [norm_nonneg z]
    exact (mul_le_mul_of_nonneg_right (hbase.trans (htwo z))
      (pow_nonneg (norm_nonneg (F z)) _)).trans (hpow z hz)

/-- The actual shifted Cauchy transform obeys the even-exponent conjugate
estimate with a constant independent of the datum and the shift. -/
theorem shiftedCauchyTransform_im_even_pow_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), Continuous f → HasCompactSupport f →
      ∀ y : ℝ, 0 < y →
      (∫ x : ℝ, (shiftedCauchyTransform f y (x : ℂ)).im^(2*n)) ≤
        C*(∫ x : ℝ, (shiftedCauchyTransform f y (x : ℂ)).re^(2*n)) := by
  obtain ⟨C,hC,hCb⟩ := realLine_im_even_pow_uniform n hn
  refine ⟨C,hC,?_⟩
  intro f hf hfc y hy
  have hF := shiftedCauchyTransform_analyticOnNhd hf hfc hy
  have hc : Continuous (fun x : ℝ => shiftedCauchyTransform f y (x : ℂ)) :=
    hF.continuousOn.comp_continuous Complex.continuous_ofReal (fun x => by simp)
  obtain ⟨B,hB,hBb⟩ := shiftedCauchyTransform_weighted_bound hf hfc hy
  obtain ⟨hint,hdecay⟩ := upper_half_even_integrable_of_weighted_bound n hn hc hB hBb
  exact hCb _ hF hint (B^(2*n)) (by positivity) hdecay

/-- Rotation by i gives the direction used for a Hilbert-transform estimate:
the real Cauchy boundary component is bounded by its Poisson component. -/
theorem shiftedCauchyTransform_re_even_pow_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), Continuous f → HasCompactSupport f →
      ∀ y : ℝ, 0 < y →
      (∫ x : ℝ, (shiftedCauchyTransform f y (x : ℂ)).re^(2*n)) ≤
        C*(∫ x : ℝ, (shiftedCauchyTransform f y (x : ℂ)).im^(2*n)) := by
  obtain ⟨C,hC,hCb⟩ := realLine_im_even_pow_uniform n hn
  refine ⟨C,hC,?_⟩
  intro f hf hfc y hy
  let F : ℂ → ℂ := fun z => Complex.I*shiftedCauchyTransform f y z
  have ha := shiftedCauchyTransform_analyticOnNhd hf hfc hy
  have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 ≤ z.im} := analyticOnNhd_const.mul ha
  have hc : Continuous (fun x : ℝ => F (x : ℂ)) :=
    hF.continuousOn.comp_continuous Complex.continuous_ofReal (fun x => by simp)
  obtain ⟨B,hB,hBb⟩ := shiftedCauchyTransform_weighted_bound hf hfc hy
  have hb : ∀ z : ℂ, 0 ≤ z.im → (1+‖z‖)*‖F z‖ ≤ B := by
    intro z hz
    simpa only [F,norm_mul,Complex.norm_I,one_mul] using hBb z hz
  obtain ⟨hint,hdecay⟩ := upper_half_even_integrable_of_weighted_bound n hn hc hB hb
  have hh := hCb F hF hint (B^(2*n)) (by positivity) hdecay
  have he (a : ℝ) : (-a)^(2*n) = a^(2*n) := by
    rw [pow_mul,pow_mul]
    congr 1
    ring
  simpa only [F,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
    Complex.mul_im,add_zero,zero_add,he] using hh

end RadialPower.ProjectedLinear
