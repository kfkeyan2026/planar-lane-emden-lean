import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open MeasureTheory Filter Set Metric
open scoped Topology

namespace RadialPower.ProjectedLinear

noncomputable def shiftedCauchyTransform
    (f : ℝ → ℝ) (y : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (f t : ℂ) *
    ((t : ℂ) - z - (y : ℂ) * Complex.I)⁻¹

theorem shiftedCauchyTransform_hasDerivAt
    {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {y : ℝ} {z₀ : ℂ}
    (hz₀ : -y < z₀.im) :
    HasDerivAt (shiftedCauchyTransform f y)
      (∫ t : ℝ, (f t : ℂ) *
        (((t : ℂ) - z₀ - (y : ℂ) * Complex.I)⁻¹) ^ 2) z₀ := by
  let b : ℝ := (z₀.im + y) / 2
  let D : ℂ → ℝ → ℂ :=
    fun z t => (t : ℂ) - z - (y : ℂ) * Complex.I
  let F : ℂ → ℝ → ℂ :=
    fun z t => (f t : ℂ) * (D z t)⁻¹
  let G : ℂ → ℝ → ℂ :=
    fun z t => (f t : ℂ) * ((D z t)⁻¹) ^ 2
  have hb : 0 < b := by
    dsimp [b]
    linarith
  have hs : ball z₀ b ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hb
  have hden : ∀ z ∈ ball z₀ b, ∀ t : ℝ, b ≤ ‖D z t‖ := by
    intro z hz t
    have hdist : ‖z - z₀‖ < b := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    have him_lower := neg_abs_le (z.im - z₀.im)
    have hzpos : b ≤ z.im + y := by
      dsimp [b] at *
      linarith
    have hdim : (D z t).im = -(z.im + y) := by
      simp only [D, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im]
      ring
    have habs : |(D z t).im| = z.im + y := by
      rw [hdim, abs_neg, abs_of_nonneg]
      linarith
    have hnorm := Complex.abs_im_le_norm (D z t)
    rw [habs] at hnorm
    exact hzpos.trans hnorm
  have hne : ∀ z ∈ ball z₀ b, ∀ t : ℝ, D z t ≠ 0 := by
    intro z hz t heq
    have h := hden z hz t
    rw [heq, norm_zero] at h
    linarith
  have hinv : ∀ z ∈ ball z₀ b, ∀ t : ℝ,
      ‖(D z t)⁻¹‖ ≤ b⁻¹ := by
    intro z hz t
    have h := one_div_le_one_div_of_le hb (hden z hz t)
    simpa only [one_div, norm_inv] using h
  have hFcont : ∀ z ∈ ball z₀ b, Continuous (F z) := by
    intro z hz
    have hD : Continuous (D z) := by
      exact (Complex.continuous_ofReal.sub continuous_const).sub continuous_const
    exact (Complex.continuous_ofReal.comp hf).mul
      (hD.inv₀ (hne z hz))
  have hGcont : ∀ z ∈ ball z₀ b, Continuous (G z) := by
    intro z hz
    have hD : Continuous (D z) := by
      exact (Complex.continuous_ofReal.sub continuous_const).sub continuous_const
    exact (Complex.continuous_ofReal.comp hf).mul
      ((hD.inv₀ (hne z hz)).pow 2)
  have hFbound : ∀ z ∈ ball z₀ b, ∀ t : ℝ,
      ‖F z t‖ ≤ b⁻¹ * ‖f t‖ := by
    intro z hz t
    have h := mul_le_mul_of_nonneg_left (hinv z hz t)
      (norm_nonneg (f t : ℂ))
    simpa [F, norm_mul, mul_comm] using h
  have hGbound : ∀ z ∈ ball z₀ b, ∀ t : ℝ,
      ‖G z t‖ ≤ (b⁻¹) ^ 2 * ‖f t‖ := by
    intro z hz t
    have hi := hinv z hz t
    have hbi : 0 < b⁻¹ := inv_pos.mpr hb
    have hsq : ‖(D z t)⁻¹‖ ^ 2 ≤ (b⁻¹) ^ 2 := by
      nlinarith [norm_nonneg ((D z t)⁻¹)]
    have h := mul_le_mul_of_nonneg_left hsq
      (norm_nonneg (f t : ℂ))
    simpa [G, norm_mul, norm_pow, mul_comm] using h
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hzself : z₀ ∈ ball z₀ b := mem_ball_self hb
  have hFint : Integrable (F z₀) := by
    exact (hfi.norm.const_mul (b⁻¹)).mono'
      (hFcont z₀ hzself).aestronglyMeasurable
      (Filter.Eventually.of_forall (hFbound z₀ hzself))
  have hdiff : ∀ t : ℝ, ∀ z ∈ ball z₀ b,
      HasDerivAt (fun w => F w t) (G z t) z := by
    intro t z hz
    have hd : HasDerivAt (fun w : ℂ => D w t) (-1) z := by
      simpa only [D, Pi.sub_def, id_eq, sub_zero, zero_sub] using
        ((hasDerivAt_const z (t : ℂ)).sub (hasDerivAt_id z)).sub
          (hasDerivAt_const z ((y : ℂ) * Complex.I))
    have hi : HasDerivAt (fun w : ℂ => (D w t)⁻¹)
        ((D z t)⁻¹ ^ 2) z := by
      convert! hd.inv (hne z hz t) using 1
      all_goals simp only [neg_neg, one_div, inv_pow]
    simpa only [F, G] using hi.const_mul (f t : ℂ)
  have hFmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) := by
    filter_upwards [hs] with z hz
    exact (hFcont z hz).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ, ∀ z ∈ ball z₀ b,
      ‖G z t‖ ≤ (b⁻¹) ^ 2 * ‖f t‖ :=
    Filter.Eventually.of_forall fun t z hz => hGbound z hz t
  have hdiff_ae : ∀ᵐ t : ℝ, ∀ z ∈ ball z₀ b,
      HasDerivAt (fun w => F w t) (G z t) z :=
    Filter.Eventually.of_forall hdiff
  have hresult :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hFmeas hFint (hGcont z₀ hzself).aestronglyMeasurable
      hbound (hfi.norm.const_mul ((b⁻¹) ^ 2)) hdiff_ae
  convert! hresult.2 using 1

theorem shiftedCauchyTransform_analyticOnNhd_strip
    {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (y : ℝ) :
    AnalyticOnNhd ℂ (shiftedCauchyTransform f y)
      {z : ℂ | -y < z.im} := by
  have hd : DifferentiableOn ℂ (shiftedCauchyTransform f y)
      {z : ℂ | -y < z.im} := by
    intro z hz
    exact (shiftedCauchyTransform_hasDerivAt hf hfc hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)

theorem shiftedCauchyTransform_analyticOnNhd
    {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {y : ℝ} (hy : 0 < y) :
    AnalyticOnNhd ℂ (shiftedCauchyTransform f y)
      {z : ℂ | 0 ≤ z.im} := by
  intro z hz
  have hstrip : -y < z.im := by
    change 0 ≤ z.im at hz
    linarith
  exact shiftedCauchyTransform_analyticOnNhd_strip hf hfc y z hstrip

end RadialPower.ProjectedLinear
