import LinearCauchyPoissonIdentity
import LinearSymmetricHilbertLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectedLinear

/-- Symmetrization of a genuine integrable function on the real line. -/
theorem integral_eq_positive_symmetrization {k : ℝ → ℝ} (hk : Integrable k) :
    (∫ t : ℝ, k t) = ∫ t in Ioi (0 : ℝ), k t+k (-t) := by
  have hs := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hk
  have hn : (∫ t in Iic (0 : ℝ), k t) = ∫ t in Ioi (0 : ℝ), k (-t) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 k).symm
  calc
    _ = (∫ t in Ioi (0 : ℝ), k t)+(∫ t in Iic (0 : ℝ), k t) := by
      simpa only [compl_Ioi] using hs.symm
    _ = (∫ t in Ioi (0 : ℝ), k t)+(∫ t in Ioi (0 : ℝ), k (-t)) := by rw [hn]
    _ = _ := (integral_add hk.integrableOn hk.comp_neg.integrableOn).symm

/-- The real component of the actual Cauchy integral is exactly the
regularized symmetric Hilbert integral. -/
theorem shiftedCauchyTransform_re_eq_regularizedSymmetricHilbert {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    (shiftedCauchyTransform f y (x : ℂ)).re = regularizedSymmetricHilbert f y x := by
  have hi := shiftedCauchyTransform_integrable hf hfc hy x
  have he (t : ℝ) : ((f t : ℂ)*
      ((t : ℂ)-(x : ℂ)-(y : ℂ)*Complex.I)⁻¹).re =
      f t*(t-x)/((t-x)^2+y^2) := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.inv_re,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,sub_zero,Complex.normSq_apply,Complex.sub_im,
      Complex.mul_im,add_zero,sub_self,zero_sub]
    have hd : (t-x)*(t-x)+(-y)*(-y) = (t-x)^2+y^2 := by ring
    rw [hd]
    ring
  have hreal : Integrable (fun t : ℝ => f t*(t-x)/((t-x)^2+y^2)) := by
    have hh := Complex.reCLM.integrable_comp hi
    change Integrable (fun t : ℝ => ((f t : ℂ)*
      ((t : ℂ)-(x : ℂ)-(y : ℂ)*Complex.I)⁻¹).re) at hh
    simpa only [he] using hh
  have hr : (shiftedCauchyTransform f y (x : ℂ)).re =
      ∫ t : ℝ, f t*(t-x)/((t-x)^2+y^2) := by
    have hh := Complex.reCLM.integral_comp_comm hi
    change (∫ t : ℝ, ((f t : ℂ)*
      ((t : ℂ)-(x : ℂ)-(y : ℂ)*Complex.I)⁻¹).re) =
      (shiftedCauchyTransform f y (x : ℂ)).re at hh
    simpa only [he] using hh.symm
  have htrans (t : ℝ) : f (x+t)*((x+t)-x)/(((x+t)-x)^2+y^2) =
      f (x+t)*t/(t^2+y^2) := by rw [add_sub_cancel_left]
  have hk : Integrable (fun t : ℝ => f (x+t)*t/(t^2+y^2)) := by
    simpa only [htrans] using hreal.comp_add_left x
  calc
    _ = ∫ t : ℝ, f t*(t-x)/((t-x)^2+y^2) := hr
    _ = ∫ t : ℝ, f (x+t)*t/(t^2+y^2) := by
      have hh := integral_add_left_eq_self (μ := volume)
        (fun t : ℝ => f t*(t-x)/((t-x)^2+y^2)) x
      simpa only [htrans] using hh.symm
    _ = ∫ t in Ioi (0 : ℝ),
        f (x+t)*t/(t^2+y^2)+f (x+(-t))*(-t)/((-t)^2+y^2) :=
      integral_eq_positive_symmetrization hk
    _ = regularizedSymmetricHilbert f y x := by
      unfold regularizedSymmetricHilbert
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [← sub_eq_add_neg,neg_sq]
      ring

end RadialPower.ProjectedLinear
