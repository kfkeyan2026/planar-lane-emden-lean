import LinearRegularizedHilbertFourier
import LinearHilbertFourierLimit
import LinearPoissonFourierLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform ComplexConjugate
namespace RadialPower.ProjectedLinear

theorem fourier_ofReal_neg (f : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun x : ℝ => (f x : ℂ)) (-ξ) =
      conj (𝓕 (fun x : ℝ => (f x : ℂ)) ξ) := by
  simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 2
  simp only [map_mul,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

/-- The negative-frequency multiplier of the actual principal value,
derived by Fourier convergence from the actual Cauchy kernel. -/
theorem hilbertTransform_fourier_nonpos {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hz : (∫ x : ℝ, f x) = 0)
    {ξ : ℝ} (hξ : ξ ≤ 0) :
    𝓕 (fun x : ℝ => (hilbertTransform f x : ℂ)) ξ =
      -Complex.I * 𝓕 (fun x : ℝ => (f x : ℂ)) ξ := by
  have hleft := regularizedHilbert_fourier_tendsto hf hfc hz ξ
  have hright := (poissonAverage_fourier_tendsto hf.continuous hfc ξ).const_mul (-Complex.I)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (regularizedHilbert_fourier_nonpos hf.continuous hfc hz hy hξ).symm

theorem hilbertTransform_fourier_pos {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hz : (∫ x : ℝ, f x) = 0)
    {ξ : ℝ} (hξ : 0 < ξ) :
    𝓕 (fun x : ℝ => (hilbertTransform f x : ℂ)) ξ =
      Complex.I * 𝓕 (fun x : ℝ => (f x : ℂ)) ξ := by
  have h := hilbertTransform_fourier_nonpos hf hfc hz (ξ := -ξ) (by linarith)
  rw [fourier_ofReal_neg, fourier_ofReal_neg] at h
  have hh := congrArg conj h
  simpa using hh

/-- On compact C1 zero-mass data, the proved principal-value operator has
the true Fourier multiplier with the convention used by this development. -/
theorem hilbertTransform_fourier_multiplier {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hz : (∫ x : ℝ, f x) = 0)
    (ξ : ℝ) :
    Integrable (hilbertTransform f) ∧
      𝓕 (fun x : ℝ => (hilbertTransform f x : ℂ)) ξ =
        (if ξ ≤ 0 then -Complex.I else Complex.I) *
          𝓕 (fun x : ℝ => (f x : ℂ)) ξ := by
  refine ⟨hilbertTransform_zero_mean_integrable hf hfc hz, ?_⟩
  by_cases hξ : ξ ≤ 0
  · simpa only [if_pos hξ] using hilbertTransform_fourier_nonpos hf hfc hz hξ
  · simpa only [if_neg hξ] using hilbertTransform_fourier_pos hf hfc hz (lt_of_not_ge hξ)

end RadialPower.ProjectedLinear
