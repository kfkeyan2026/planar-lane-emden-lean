import LinearCauchyConjugateBounds
import LinearCauchyPoissonIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
namespace RadialPower.ProjectedLinear

/-- The actual regularized Hilbert integral, with the sign convention coming
from the Cauchy kernel (t-x-iy) inverse. -/
def regularizedHilbert (f : ℝ → ℝ) (y x : ℝ) : ℝ :=
  Real.pi⁻¹*(shiftedCauchyTransform f y (x : ℂ)).re

/-- A genuine even-exponent bound for the actual regularized Hilbert
transform, with the constant chosen before both the datum and the height. -/
theorem regularizedHilbert_even_pow_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), Continuous f → HasCompactSupport f →
      ∀ y : ℝ, 0 < y →
      Integrable (fun x : ℝ => regularizedHilbert f y x^(2*n)) ∧
      (∫ x : ℝ, regularizedHilbert f y x^(2*n)) ≤ C*(∫ x : ℝ, f x^(2*n)) := by
  obtain ⟨C,hC,hCb⟩ := shiftedCauchyTransform_re_even_pow_uniform n hn
  refine ⟨C,hC,?_⟩
  intro f hf hfc y hy
  have hF := shiftedCauchyTransform_analyticOnNhd hf hfc hy
  have hc : Continuous (fun x : ℝ => shiftedCauchyTransform f y (x : ℂ)) :=
    hF.continuousOn.comp_continuous Complex.continuous_ofReal (fun x => by simp)
  obtain ⟨B,hB,hBb⟩ := shiftedCauchyTransform_weighted_bound hf hfc hy
  have hint := (upper_half_even_integrable_of_weighted_bound n hn hc hB hBb).1
  have hreal : Integrable (fun x : ℝ =>
      (shiftedCauchyTransform f y (x : ℂ)).re^(2*n)) := by
    apply hint.mono' ((Complex.continuous_re.comp hc).pow _).aestronglyMeasurable
    filter_upwards [] with x
    change ‖(shiftedCauchyTransform f y (x : ℂ)).re^(2*n)‖ ≤ _
    simp only [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hreg : Integrable (fun x : ℝ => regularizedHilbert f y x^(2*n)) := by
    simpa only [regularizedHilbert,mul_pow] using hreal.const_mul (Real.pi⁻¹^(2*n))
  refine ⟨hreg,?_⟩
  have hconj := hCb f hf hfc y hy
  have hpoisson := (poissonAverage_even_power_contraction hf hfc hy hn).2
  have hscale : (∫ x : ℝ, (shiftedCauchyTransform f y (x : ℂ)).im^(2*n)) =
      Real.pi^(2*n)*(∫ x : ℝ, poissonAverage f y x^(2*n)) := by
    simp_rw [shiftedCauchyTransform_im_eq_poissonAverage hf hfc hy,mul_pow]
    exact integral_const_mul _ _
  have hscale2 : (∫ x : ℝ, regularizedHilbert f y x^(2*n)) =
      Real.pi⁻¹^(2*n)*(∫ x : ℝ, (shiftedCauchyTransform f y (x : ℂ)).re^(2*n)) := by
    simp only [regularizedHilbert,mul_pow,integral_const_mul]
  rw [hscale2]
  calc
    _ ≤ Real.pi⁻¹^(2*n)*(C*(∫ x : ℝ,
        (shiftedCauchyTransform f y (x : ℂ)).im^(2*n))) :=
      mul_le_mul_of_nonneg_left hconj (by positivity)
    _ = C*(∫ x : ℝ, poissonAverage f y x^(2*n)) := by
      rw [hscale]
      have hp : Real.pi⁻¹^(2*n)*Real.pi^(2*n) = 1 := by
        rw [← mul_pow,inv_mul_cancel₀ Real.pi_ne_zero,one_pow]
      calc
        _ = C*((Real.pi⁻¹^(2*n)*Real.pi^(2*n))*
            (∫ x : ℝ, poissonAverage f y x^(2*n))) := by ring
        _ = _ := by rw [hp,one_mul]
    _ ≤ C*(∫ x : ℝ, f x^(2*n)) := mul_le_mul_of_nonneg_left hpoisson hC.le

end RadialPower.ProjectedLinear
