import LinearPoissonEvenContraction
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Cauchy
import Mathlib

open MeasureTheory Filter Set
open scoped FourierTransform Convolution Topology NNReal ENNReal

noncomputable section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace RadialPower.ProjectedLinear

private def poissonFourierDensity (y t : ℝ) : ℝ :=
  y / (Real.pi * (t ^ 2 + y ^ 2))

private theorem poissonFourierDensity_eq_cauchy
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    poissonFourierDensity y t =
      ProbabilityTheory.cauchyPDFReal 0 (⟨y, hy.le⟩ : ℝ≥0) t := by
  simp only [poissonFourierDensity, ProbabilityTheory.cauchyPDFReal, sub_zero]
  change y / (Real.pi * (t ^ 2 + y ^ 2)) =
    Real.pi⁻¹ * y * (t ^ 2 + y ^ 2)⁻¹
  rw [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem poissonFourierDensity_integrable
    {y : ℝ} (hy : 0 < y) :
    Integrable (poissonFourierDensity y) (volume : Measure ℝ) := by
  have h :
      poissonFourierDensity y =
        ProbabilityTheory.cauchyPDFReal 0 (⟨y, hy.le⟩ : ℝ≥0) :=
    funext (poissonFourierDensity_eq_cauchy hy)
  rw [h]
  exact ProbabilityTheory.integrable_cauchyPDFReal 0

private theorem poissonFourierDensity_mass
    {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, poissonFourierDensity y t) = 1 := by
  have hγ : (⟨y, hy.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have : y = 0 := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    exact hy.ne' this
  have h :
      poissonFourierDensity y =
        ProbabilityTheory.cauchyPDFReal 0 (⟨y, hy.le⟩ : ℝ≥0) :=
    funext (poissonFourierDensity_eq_cauchy hy)
  rw [h]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 hγ

private theorem poissonFourierDensity_scaling
    {y : ℝ} (hy : 0 < y) (s : ℝ) :
    y * poissonFourierDensity y (y * s) =
      poissonFourierDensity 1 s := by
  have hd : s ^ 2 + 1 ≠ 0 := by positivity
  have hdy : (y * s) ^ 2 + y ^ 2 ≠ 0 := by positivity
  unfold poissonFourierDensity
  field_simp [hy.ne', Real.pi_ne_zero, hd, hdy]

private def poissonFourierScaledIntegrand (ξ y s : ℝ) : ℂ :=
  (poissonFourierDensity 1 s : ℂ) *
    Complex.exp (((-2 * Real.pi * (y * s) * ξ : ℝ) : ℂ) * Complex.I)

private theorem poissonFourierDensity_fourier_scaling
    {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    𝓕 (fun t : ℝ => (poissonFourierDensity y t : ℂ)) ξ =
      ∫ s : ℝ, poissonFourierScaledIntegrand ξ y s := by
  let g : ℝ → ℂ := fun t =>
    Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) *
      (poissonFourierDensity y t : ℂ)
  have hchange :
      (∫ s : ℝ, y • g (y * s)) = ∫ t : ℝ, g t := by
    rw [integral_smul, Measure.integral_comp_mul_left, smul_smul]
    have ha : y * |y⁻¹| = 1 := by
      rw [abs_of_pos (inv_pos.mpr hy)]
      exact mul_inv_cancel₀ hy.ne'
    rw [ha, one_smul]
  have hpoint (s : ℝ) :
      y • g (y * s) = poissonFourierScaledIntegrand ξ y s := by
    change
      (y : ℂ) *
          (Complex.exp
              (((-2 * Real.pi * (y * s) * ξ : ℝ) : ℂ) * Complex.I) *
            (poissonFourierDensity y (y * s) : ℂ)) =
        (poissonFourierDensity 1 s : ℂ) *
          Complex.exp
            (((-2 * Real.pi * (y * s) * ξ : ℝ) : ℂ) * Complex.I)
    calc
      _ = ((y * poissonFourierDensity y (y * s) : ℝ) : ℂ) *
          Complex.exp
            (((-2 * Real.pi * (y * s) * ξ : ℝ) : ℂ) * Complex.I) := by
              push_cast
              ring
      _ = _ := by rw [poissonFourierDensity_scaling hy s]
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t : ℝ, g t) = _
  rw [← hchange]
  exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

private theorem poissonFourierScaledIntegral_tendsto (ξ : ℝ) :
    Tendsto
      (fun y : ℝ => ∫ s : ℝ, poissonFourierScaledIntegrand ξ y s)
      (𝓝 0) (𝓝 (1 : ℂ)) := by
  have hk :
      Integrable (poissonFourierDensity 1) (volume : Measure ℝ) :=
    poissonFourierDensity_integrable zero_lt_one
  have hkc :
      Integrable (fun s : ℝ => (poissonFourierDensity 1 s : ℂ))
        (volume : Measure ℝ) := hk.ofReal
  have hnorm (a : ℝ) :
      ‖Complex.exp ((a : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hlim :
      ∀ᵐ s : ℝ ∂volume,
        Tendsto (fun y : ℝ => poissonFourierScaledIntegrand ξ y s)
          (𝓝 0) (𝓝 (poissonFourierDensity 1 s : ℂ)) := by
    exact Filter.Eventually.of_forall fun s => by
      have hc :
          Continuous (fun y : ℝ => poissonFourierScaledIntegrand ξ y s) := by
        unfold poissonFourierScaledIntegrand
        fun_prop
      simpa [poissonFourierScaledIntegrand] using hc.tendsto 0
  have h :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure ℝ))
      (l := 𝓝 (0 : ℝ))
      (F := fun y s => poissonFourierScaledIntegrand ξ y s)
      (f := fun s => (poissonFourierDensity 1 s : ℂ))
      (fun s => ‖poissonFourierDensity 1 s‖)
      (Filter.Eventually.of_forall fun y => by
        have he :
            Continuous (fun s : ℝ =>
              Complex.exp
                (((-2 * Real.pi * (y * s) * ξ : ℝ) : ℂ) * Complex.I)) := by
          fun_prop
        exact hkc.aestronglyMeasurable.mul he.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y =>
        Filter.Eventually.of_forall fun s => by
          simp only [poissonFourierScaledIntegrand, norm_mul, hnorm,
            mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact le_rfl)
      hk.norm hlim
  have hm :
      (∫ s : ℝ, (poissonFourierDensity 1 s : ℂ)) = 1 := by
    rw [integral_complex_ofReal, poissonFourierDensity_mass zero_lt_one]
    simp
  simpa only [hm] using h

private theorem poissonFourierDensity_fourier_tendsto (ξ : ℝ) :
    Tendsto
      (fun y : ℝ =>
        𝓕 (fun t : ℝ => (poissonFourierDensity y t : ℂ)) ξ)
      (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
  have h :=
    (poissonFourierScaledIntegral_tendsto ξ).mono_left
      (nhdsWithin_le_nhds :
        nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (poissonFourierDensity_fourier_scaling hy ξ).symm

private theorem poissonAverage_complex_eq_convolution
    (f : ℝ → ℝ) (y : ℝ) :
    (fun x : ℝ => (poissonAverage f y x : ℂ)) =
      (fun t : ℝ => (poissonFourierDensity y t : ℂ)) ⋆[
        ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun x : ℝ => (f x : ℂ)) := by
  funext x
  change
    ((∫ t : ℝ, poissonFourierDensity y t * f (x - t) : ℝ) : ℂ) =
      ∫ t : ℝ,
        (poissonFourierDensity y t : ℂ) * (f (x - t) : ℂ)
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
    simp only [Complex.ofReal_mul])

theorem poissonAverage_fourier_tendsto
    {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (ξ : ℝ) :
    Tendsto
      (fun y : ℝ => 𝓕 (fun x : ℝ => (poissonAverage f y x : ℂ)) ξ)
      (nhdsWithin 0 (Ioi 0))
      (nhds (𝓕 (fun x : ℝ => (f x : ℂ)) ξ)) := by
  have hfi : Integrable f (volume : Measure ℝ) :=
    hf.integrable_of_hasCompactSupport hfc
  have hfic :
      Integrable (fun x : ℝ => (f x : ℂ)) (volume : Measure ℝ) :=
    hfi.ofReal
  have h :=
    (poissonFourierDensity_fourier_tendsto ξ).mul_const
      (𝓕 (fun x : ℝ => (f x : ℂ)) ξ)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [poissonAverage_complex_eq_convolution]
  exact
    (Real.fourier_mul_convolution_eq
      (poissonFourierDensity_integrable hy).ofReal hfic ξ).symm

end RadialPower.ProjectedLinear
