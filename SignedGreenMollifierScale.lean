import Mathlib
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Rescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual two-dimensional mass-preserving rescaling. -/
def scaledKernel (K : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ε⁻¹ ^ 2 * K (ε⁻¹ • x)

theorem scaledKernel_contDiff (K : E → ℝ) {ε : ℝ} {n : ℕ∞}
    (hK : ContDiff ℝ n K) : ContDiff ℝ n (scaledKernel K ε) := by
  have hT : ContDiff ℝ n (fun x : E => ε⁻¹ • x) := contDiff_id.const_smul _
  exact contDiff_const.mul (hK.comp hT)

theorem scaledKernel_hasCompactSupport (K : E → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hK : HasCompactSupport K) :
    HasCompactSupport (scaledKernel K ε) := by
  let T : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_ne_zero hε.ne'))
  exact (hK.comp_homeomorph T.toHomeomorph).mul_left

theorem scaledKernel_iteratedFDeriv (K : E → ℝ) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (scaledKernel K ε) x =
      (ε⁻¹ ^ 2 * ε⁻¹ ^ n) • iteratedFDeriv ℝ n K (ε⁻¹ • x) := by
  exact DifferentialGeometry.Analysis.iteratedFDeriv_smul_comp_smul_of_ne_zero
    K ε⁻¹ (ε⁻¹ ^ 2) (inv_ne_zero hε.ne') (pow_ne_zero _ (inv_ne_zero hε.ne')) n x

theorem scaledKernel_jet_integrable (K : E → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (n : ℕ) :
    Integrable (fun x => ‖iteratedFDeriv ℝ n (scaledKernel K ε) x‖) volume := by
  exact ((scaledKernel_contDiff K hK).continuous_iteratedFDeriv
    (mod_cast le_top)).norm.integrable_of_hasCompactSupport
      ((scaledKernel_hasCompactSupport K hε hc).iteratedFDeriv n).norm

theorem scaledKernel_jet_l1 (K : E → ℝ) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) :
    (∫ x : E, ‖iteratedFDeriv ℝ n (scaledKernel K ε) x‖) =
      ε⁻¹ ^ n * (∫ x : E, ‖iteratedFDeriv ℝ n K x‖) := by
  simp_rw [scaledKernel_iteratedFDeriv K hε n, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr hε.le) _))]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : E => ‖iteratedFDeriv ℝ n K x‖) hε.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp

end RadialPower.SignedGreen
