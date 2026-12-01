import LinearCompactAngularAverage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def rayAngularAverage (μ : Measure X) (f : E → ℝ) (e : X → E) (w : X → ℝ)
    (r : ℝ) : ℝ := ∫ a, f (r • e a) * w a ∂μ

/-- Actual radial first and second derivatives of a weighted compact family
of rays. The spatial C2 hypothesis is exactly the classical one; no third
derivative or proposed Fourier derivative is assumed. -/
theorem rayAngularAverage_contDiff_two (μ : Measure X) [IsFiniteMeasure μ]
    {f : E → ℝ} {e : X → E} {w : X → ℝ}
    (hf : ContDiff ℝ 2 f) (he : Continuous e) (hw : Continuous w) :
    ContDiff ℝ 2 (rayAngularAverage μ f e w) ∧
    (∀ r, deriv (rayAngularAverage μ f e w) r =
      ∫ a, fderiv ℝ f (r • e a) (e a) * w a ∂μ) ∧
    (∀ r, deriv (deriv (rayAngularAverage μ f e w)) r =
      ∫ a, fderiv ℝ (fderiv ℝ f) (r • e a) (e a) (e a) * w a ∂μ) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hddf : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv (by norm_num)
  have hF : Continuous (fun z : ℝ × X => f (z.1 • e z.2) * w z.2) := by fun_prop
  have hD : Continuous (fun z : ℝ × X => fderiv ℝ f (z.1 • e z.2) (e z.2) * w z.2) := by
    fun_prop
  have hDD : Continuous (fun z : ℝ × X =>
      fderiv ℝ (fderiv ℝ f) (z.1 • e z.2) (e z.2) (e z.2) * w z.2) := by fun_prop
  apply compact_average_contDiff_two μ hF hD hDD
  · intro r a
    have hc : HasDerivAt (fun t : ℝ => t • e a) (e a) r := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id r).smul_const (e a)
    exact (((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r hc).mul_const (w a))
  · intro r a
    have hc : HasDerivAt (fun t : ℝ => t • e a) (e a) r := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id r).smul_const (e a)
    have hd := ((hdf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r hc).clm_apply
      (hasDerivAt_const r (e a))
    convert! hd.mul_const (w a) using 1
    simp only [map_zero, add_zero]

/-- A bounded actual plane function has bounded actual angular coefficients;
the constant is the genuine finite integral of the absolute angular weight. -/
theorem rayAngularAverage_abs_bound (μ : Measure X) [IsFiniteMeasure μ]
    {f : E → ℝ} {e : X → E} {w : X → ℝ} {M : ℝ}
    (hf : Continuous f) (he : Continuous e) (hw : Continuous w)
    (hbound : ∀ x, |f x| ≤ M) (r : ℝ) :
    |rayAngularAverage μ f e w r| ≤ M * ∫ a, |w a| ∂μ := by
  have hwI : Integrable w μ := by
    simpa only [ContinuousMap.coe_mk, mul_one] using SignedGreen.continuous_test_mul_integrable μ
      (integrable_const (1:ℝ)) (⟨w,hw⟩ : C(X,ℝ))
  have hc : Continuous (fun a => f (r • e a)) := by fun_prop
  have hi : Integrable (fun a => f (r • e a) * w a) μ :=
    SignedGreen.continuous_test_mul_integrable μ hwI ⟨_,hc⟩
  calc
    _ ≤ ∫ a, |f (r • e a) * w a| ∂μ := by
      simpa only [rayAngularAverage, Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun a => f (r • e a) * w a) (μ := μ))
    _ ≤ ∫ a, M * |w a| ∂μ := by
      apply integral_mono hi.abs (hwI.abs.const_mul M)
      intro a
      change |f (r • e a) * w a| ≤ M * |w a|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

end RadialPower.LinearInverse
