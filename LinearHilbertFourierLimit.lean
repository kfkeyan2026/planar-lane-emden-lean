import LinearHilbertZeroMeanMajorant
import LinearHilbertLp
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace RadialPower.ProjectedLinear

theorem regularizedHilbert_tendsto {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (x : ℝ) :
    Tendsto (fun y : ℝ => regularizedHilbert f y x) (𝓝[>] 0)
      (𝓝 (hilbertTransform f x)) := by
  have h := (regularizedSymmetricHilbert_tendsto hf hfc x).const_mul Real.pi⁻¹
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  change Real.pi⁻¹ * regularizedSymmetricHilbert f y x =
    Real.pi⁻¹ * (shiftedCauchyTransform f y (x : ℂ)).re
  rw [shiftedCauchyTransform_re_eq_regularizedSymmetricHilbert hf.continuous hfc hy x]

theorem regularizedHilbert_continuous {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {y : ℝ} (hy : 0 < y) :
    Continuous (regularizedHilbert f y) := by
  have hF := shiftedCauchyTransform_analyticOnNhd hf hfc hy
  have hc : Continuous (fun x : ℝ => shiftedCauchyTransform f y (x : ℂ)) :=
    hF.continuousOn.comp_continuous Complex.continuous_ofReal (fun x => by simp)
  exact continuous_const.mul (Complex.continuous_re.comp hc)

/-- The actual zero-mass principal value is integrable, with a majorant
obtained from the genuine regularized transforms, uniformly in height. -/
theorem hilbertTransform_zero_mean_integrable {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hz : (∫ x : ℝ, f x) = 0) :
    Integrable (hilbertTransform f) := by
  obtain ⟨B, _, hB⟩ := regularizedHilbert_zero_mean_uniform_majorant hf hfc hz
  apply (integrable_inv_one_add_sq.const_mul B).mono'
    (hilbertTransform_stronglyMeasurable hf.continuous).aestronglyMeasurable
  filter_upwards [] with x
  have ht := (regularizedHilbert_tendsto hf hfc x).norm
  have hb : ∀ᶠ y : ℝ in 𝓝[>] 0, ‖regularizedHilbert f y x‖ ≤ B / (1+x^2) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hB y hy x
  simpa only [div_eq_mul_inv] using le_of_tendsto ht hb

/-- Fourier passage to the true principal value uses the proved common
integrable majorant; no Fourier multiplier identity is assumed. -/
theorem regularizedHilbert_fourier_tendsto {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hz : (∫ x : ℝ, f x) = 0)
    (ξ : ℝ) :
    Tendsto (fun y : ℝ => 𝓕 (fun x : ℝ => (regularizedHilbert f y x : ℂ)) ξ)
      (𝓝[>] 0) (𝓝 (𝓕 (fun x : ℝ => (hilbertTransform f x : ℂ)) ξ)) := by
  obtain ⟨B, _, hB⟩ := regularizedHilbert_zero_mean_uniform_majorant hf hfc hz
  let e : ℝ → ℂ := fun x => Complex.exp (((-2*Real.pi*x*ξ : ℝ) : ℂ)*Complex.I)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hen (x : ℝ) : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
  have hm : ∀ᶠ y : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun x : ℝ => e x * (regularizedHilbert f y x : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (he.mul (Complex.continuous_ofReal.comp
      (regularizedHilbert_continuous hf.continuous hfc hy))).aestronglyMeasurable
  have hb : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ x : ℝ,
      ‖e x * (regularizedHilbert f y x : ℂ)‖ ≤ B*(1+x^2)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [] with x
    simpa only [norm_mul, hen, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv] using hB y hy x
  have ht : ∀ᵐ x : ℝ, Tendsto
      (fun y : ℝ => e x * (regularizedHilbert f y x : ℂ)) (𝓝[>] 0)
      (𝓝 (e x * (hilbertTransform f x : ℂ))) := by
    filter_upwards [] with x
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (regularizedHilbert_tendsto hf hfc x)).const_mul (e x)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := 𝓝[>] (0 : ℝ))
    (fun x => B*(1+x^2)⁻¹) hm hb (integrable_inv_one_add_sq.const_mul B) ht
  simpa only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, e] using h

end RadialPower.ProjectedLinear
