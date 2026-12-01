import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PlanarPDE.LeastEnergy

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

/-- The actual integral pairing of conjugate real Lp spaces. -/
def realLpPairing : Lp ℝ p μ →L[ℝ] Lp ℝ q μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ p q

theorem realLpPairing_apply (f : Lp ℝ p μ) (g : Lp ℝ q μ) :
    realLpPairing μ p q f g = ∫x, f x*g x ∂μ := by
  simpa only [realLpPairing,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using
    (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing_eq_integral f g

theorem realLpPairing_bound (f : Lp ℝ p μ) (g : Lp ℝ q μ) :
    |realLpPairing μ p q f g| ≤ ‖f‖*‖g‖ := by
  let B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  have he : realLpPairing μ p q f g = L1.integral (B.holder 1 f g) := by
    rw [L1.integral_eq' ℝ]
    rfl
  rw [he,←Real.norm_eq_abs]
  calc
    ‖L1.integral (B.holder 1 f g)‖ ≤ ‖B.holder 1 f g‖ := L1.norm_integral_le _
    _ ≤ ‖B‖*‖f‖*‖g‖ := B.norm_holder_apply_apply_le f g
    _ ≤ ‖f‖*‖g‖ := by
      have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
      nlinarith [norm_nonneg f,norm_nonneg g,mul_nonneg (norm_nonneg f) (norm_nonneg g)]

end PlanarPDE.LeastEnergy
