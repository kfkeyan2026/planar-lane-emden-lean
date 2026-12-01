import LinearCauchyTransformAnalytic
import LinearPoissonEvenContraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectedLinear

/-- The boundary integral defining the actual Cauchy transform is integrable. -/
theorem shiftedCauchyTransform_integrable {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    Integrable (fun t : ℝ => (f t : ℂ)*
      ((t : ℂ)-(x : ℂ)-(y : ℂ)*Complex.I)⁻¹) := by
  have hn (t : ℝ) : (t : ℂ)-(x : ℂ)-(y : ℂ)*Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,sub_self,zero_sub,
      Complex.zero_im,neg_eq_zero] at hh
    exact hy.ne' hh
  have hc : Continuous (fun t : ℝ => (f t : ℂ)*
      ((t : ℂ)-(x : ℂ)-(y : ℂ)*Complex.I)⁻¹) :=
    (Complex.continuous_ofReal.comp hf).mul
      (((Complex.continuous_ofReal.sub continuous_const).sub continuous_const).inv₀ hn)
  have hs0 : HasCompactSupport (fun t : ℝ => (f t : ℂ)) :=
    hfc.comp_left (g := Complex.ofReal) rfl
  have hs : HasCompactSupport (fun t : ℝ => (f t : ℂ)*
      ((t : ℂ)-(x : ℂ)-(y : ℂ)*Complex.I)⁻¹) :=
    hs0.mul_right
  exact hc.integrable_of_hasCompactSupport hs

/-- The imaginary component of the genuine Cauchy transform is exactly the
normalized Poisson integral multiplied by pi. -/
theorem shiftedCauchyTransform_im_eq_poissonAverage {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    (shiftedCauchyTransform f y (x : ℂ)).im = Real.pi*poissonAverage f y x := by
  have hi := shiftedCauchyTransform_integrable hf hfc hy x
  have hm : (shiftedCauchyTransform f y (x : ℂ)).im =
      ∫ t : ℝ, f t*(y/((t-x)^2+y^2)) := by
    have hiim := Complex.imCLM.integral_comp_comm hi
    change (∫ t : ℝ, ((f t : ℂ)*
      ((t : ℂ)-(x : ℂ)-(y : ℂ)*Complex.I)⁻¹).im) =
      (shiftedCauchyTransform f y (x : ℂ)).im at hiim
    rw [← hiim]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.inv_im,Complex.sub_im,Complex.mul_im,Complex.I_im,Complex.I_re,
      mul_one,mul_zero,add_zero,sub_self,zero_sub,neg_neg,Complex.normSq_apply,
      Complex.sub_re,Complex.mul_re,sub_zero]
    congr 2
    ring
  rw [hm,poissonAverage,← integral_const_mul]
  calc
    (∫ t : ℝ, f t*(y/((t-x)^2+y^2))) =
        ∫ t : ℝ, f (x-t)*(y/(((x-t)-x)^2+y^2)) :=
      (integral_sub_left_eq_self (fun t : ℝ => f t*(y/((t-x)^2+y^2))) volume x).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      have he : ((x-t)-x)^2 = t^2 := by ring
      rw [he]
      field_simp [Real.pi_ne_zero]

end RadialPower.ProjectedLinear
