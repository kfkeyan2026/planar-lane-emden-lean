import LinearCauchyFourierZero
import LinearRegularizedHilbertEven
import Mathlib.Analysis.Fourier.FourierTransform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace RadialPower.ProjectedLinear

theorem integrable_fourier_exp_mul {F : ℝ → ℂ} (hF : Integrable F) (ξ : ℝ) :
    Integrable (fun x : ℝ =>
      Complex.exp (((-2*Real.pi*x*ξ : ℝ) : ℂ)*Complex.I)*F x) := by
  have he : Continuous (fun x : ℝ =>
      Complex.exp (((-2*Real.pi*x*ξ : ℝ) : ℂ)*Complex.I)) := by fun_prop
  apply hF.norm.mono' (he.aestronglyMeasurable.mul hF.aestronglyMeasurable)
  filter_upwards [] with x
  simp [Complex.norm_exp]

theorem fourier_complex_re_im {F : ℝ → ℂ} (hF : Integrable F) (ξ : ℝ) :
    𝓕 F ξ = 𝓕 (fun x : ℝ => (F x |>.re : ℂ)) ξ +
      Complex.I * 𝓕 (fun x : ℝ => (F x |>.im : ℂ)) ξ := by
  have hr := integrable_fourier_exp_mul (Complex.reCLM.integrable_comp hF).ofReal ξ
  have hi := integrable_fourier_exp_mul (Complex.imCLM.integrable_comp hF).ofReal ξ
  change Integrable (fun x : ℝ => Complex.exp (((-2*Real.pi*x*ξ : ℝ) : ℂ)*Complex.I)*
    ((F x).re : ℂ)) at hr
  change Integrable (fun x : ℝ => Complex.exp (((-2*Real.pi*x*ξ : ℝ) : ℂ)*Complex.I)*
    ((F x).im : ℂ)) at hi
  simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  rw [← integral_const_mul, ← integral_add hr (hi.const_mul Complex.I)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hh := Complex.re_add_im (F x)
  calc
    _ = Complex.exp (((-2*Real.pi*x*ξ : ℝ) : ℂ)*Complex.I)*
        ((F x).re + (F x).im*Complex.I) := by rw [hh]
    _ = _ := by ring

theorem fourier_ofReal_const_mul (a : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun x : ℝ => ((a*f x : ℝ) : ℂ)) ξ =
      (a : ℂ)*𝓕 (fun x : ℝ => (f x : ℂ)) ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  push_cast
  ring

/-- The genuine shifted Cauchy transform fixes the sign and normalization
of the negative-frequency regularized Hilbert multiplier. -/
theorem regularizedHilbert_fourier_nonpos {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hz : (∫ x : ℝ, f x) = 0)
    {y : ℝ} (hy : 0 < y) {ξ : ℝ} (hξ : ξ ≤ 0) :
    𝓕 (fun x : ℝ => (regularizedHilbert f y x : ℂ)) ξ =
      -Complex.I * 𝓕 (fun x : ℝ => (poissonAverage f y x : ℂ)) ξ := by
  have ha : 2*Real.pi*ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hξ
  obtain ⟨hi,hzero⟩ := shiftedCauchyTransform_zero_mean_negative_frequency hf hfc hz hy ha
  have he : 𝓕 (fun x : ℝ => shiftedCauchyTransform f y (x : ℂ)) ξ = 0 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc
      _ = ∫ x : ℝ, shiftedCauchyTransform f y (x : ℂ)*
          Complex.exp (-Complex.I*((2*Real.pi*ξ : ℝ) : ℂ)*(x : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hh : (((-2*Real.pi*x*ξ : ℝ) : ℂ)*Complex.I) =
            -Complex.I*((2*Real.pi*ξ : ℝ) : ℂ)*(x : ℂ) := by push_cast; ring
        change Complex.exp _ * shiftedCauchyTransform f y (x : ℂ) = _
        rw [hh,mul_comm]
      _ = 0 := hzero
  have hdecomp := fourier_complex_re_im hi ξ
  have hre (x : ℝ) : (shiftedCauchyTransform f y (x : ℂ)).re =
      Real.pi * regularizedHilbert f y x := by
    dsimp [regularizedHilbert]
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  simp_rw [hre, shiftedCauchyTransform_im_eq_poissonAverage hf hfc hy,
    fourier_ofReal_const_mul] at hdecomp
  rw [he] at hdecomp
  have hprod : (Real.pi : ℂ) *
      (𝓕 (fun x : ℝ => (regularizedHilbert f y x : ℂ)) ξ +
        Complex.I*𝓕 (fun x : ℝ => (poissonAverage f y x : ℂ)) ξ) = 0 := by
    calc
      _ = _ := by ring
      _ = 0 := hdecomp.symm
  have hs := (mul_eq_zero.mp hprod).resolve_left
    (by exact_mod_cast Real.pi_ne_zero)
  linear_combination hs

end RadialPower.ProjectedLinear
