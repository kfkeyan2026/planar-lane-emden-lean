import GreenQuotientLpExtension
import Mathlib.MeasureTheory.Function.Holder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
variable (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]

/-- Integration against any actual bounded measurable test is continuous on
the complete Lp quotient, including at the endpoint p=1. -/
def lpBoundedTest (φ : X → ℝ) (hφ : MemLp φ ∞ μ) : Lp ℝ p μ →L[ℝ] ℝ :=
  haveI := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  haveI : Fact (1 ≤ (1-p⁻¹)⁻¹) := by simp [fact_iff]
  ((ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ p (1-p⁻¹)⁻¹).flip
    ((hφ.mono_exponent le_top).toLp φ)

theorem lpBoundedTest_apply (φ : X → ℝ) (hφ : MemLp φ ∞ μ) (f : Lp ℝ p μ) :
    lpBoundedTest μ p φ hφ f = ∫x, f x * φ x ∂μ := by
  have := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  have : Fact (1 ≤ (1-p⁻¹)⁻¹) := by simp [fact_iff]
  simp only [lpBoundedTest, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(hφ.mono_exponent (show (1-p⁻¹)⁻¹ ≤ ∞ from le_top)).coeFn_toLp] with x hx
  simp [hx]

theorem continuous_lp_integral_mul (φ : X → ℝ) (hφ : MemLp φ ∞ μ) :
    Continuous (fun f : Lp ℝ p μ => ∫x, f x * φ x ∂μ) := by
  exact (lpBoundedTest μ p φ hφ).continuous.congr (lpBoundedTest_apply μ p φ hφ)

theorem integrable_lp_mul_bounded (φ : X → ℝ) (hφ : MemLp φ ∞ μ)
    (f : Lp ℝ p μ) : Integrable (fun x => f x * φ x) μ := by
  have := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  exact (Lp.memLp f).integrable_mul (hφ.mono_exponent
    (show (1-p⁻¹)⁻¹ ≤ ∞ from le_top))

end PlanarPDE.GreenQuotient
